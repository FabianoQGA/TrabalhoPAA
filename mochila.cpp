#include <algorithm>
#include <array>
#include <chrono>
#include <cstddef>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <limits>
#include <random>
#include <stdexcept>
#include <string_view>
#include <utility>
#include <vector>

namespace {

using Inteiro = std::int64_t;
using Decisao = std::vector<std::uint8_t>;
constexpr Inteiro maximo = std::numeric_limits<Inteiro>::max();

struct Caixa {
    Inteiro peso;
    Inteiro frete;
    std::size_t indice;
};

struct Instancia {
    Inteiro capacidade;
    std::vector<Caixa> caixas;
};

struct Solucao {
    Decisao escolhas;
    Inteiro peso = 0;
    Inteiro frete = 0;
    std::uint64_t nos = 0;
};

enum class Metodo { backtracking, branch_and_bound };

// Compara a/b com c/d. Se os produtos cruzados nao couberem, compara
// os quocientes inteiros e inverte as fracoes dos restos a cada passo.
int comparar_fracoes(Inteiro a, Inteiro b, Inteiro c, Inteiro d) {
    if (a <= maximo / d && c <= maximo / b) {
        const Inteiro esquerda = a * d;
        const Inteiro direita = c * b;
        return (esquerda > direita) - (esquerda < direita);
    }

    int sinal = 1;
    while (true) {
        const Inteiro esquerda = a / b;
        const Inteiro direita = c / d;
        if (esquerda != direita) {
            return sinal * ((esquerda > direita) - (esquerda < direita));
        }
        a %= b;
        c %= d;
        if (a == 0 || c == 0) {
            return sinal * ((a > c) - (a < c));
        }
        std::swap(a, b);
        std::swap(c, d);
        sinal = -sinal;
    }
}

bool pode_melhorar(const std::vector<Caixa>& caixas, std::size_t proxima,
                   Inteiro restante, Inteiro frete, Inteiro melhor) {
    if (melhor == maximo) {
        return false;
    }
    if (frete > melhor) {
        return true;
    }
    for (std::size_t i = proxima; i < caixas.size() && restante > 0; ++i) {
        const Caixa& caixa = caixas[i];
        if (caixa.peso > restante) {
            // O limite fracionario precisa atingir pelo menos melhor + 1.
            const Inteiro ganho = melhor - frete + 1;
            return comparar_fracoes(caixa.frete, caixa.peso, ganho, restante) >= 0;
        }
        restante -= caixa.peso;
        frete += caixa.frete;
        if (frete > melhor) {
            return true;
        }
    }
    return false;
}

enum class Etapa { entrada, excluir, retorno };

struct Estado {
    std::size_t proxima;
    Inteiro restante;
    Inteiro frete;
    Etapa etapa = Etapa::entrada;
};

Solucao resolver(const Instancia& instancia, Metodo metodo) {
    auto caixas = instancia.caixas;
    if (metodo == Metodo::branch_and_bound) {
        std::sort(caixas.begin(), caixas.end(), [](const Caixa& a, const Caixa& b) {
            const int ordem = comparar_fracoes(a.frete, a.peso, b.frete, b.peso);
            return ordem == 0 ? a.indice < b.indice : ordem > 0;
        });
    }

    Decisao escolhas(caixas.size(), 0);
    Solucao melhor{escolhas};
    std::vector<Estado> pilha;
    pilha.reserve(caixas.size() + 1);
    pilha.push_back({0, instancia.capacidade, 0});

    while (!pilha.empty()) {
        Estado& estado = pilha.back();
        switch (estado.etapa) {
        case Etapa::entrada: {
            ++melhor.nos;
            if (estado.proxima == caixas.size()) {
                if (estado.frete > melhor.frete) {
                    melhor.escolhas = escolhas;
                    melhor.peso = instancia.capacidade - estado.restante;
                    melhor.frete = estado.frete;
                }
                pilha.pop_back();
                break;
            }

            if (metodo == Metodo::branch_and_bound &&
                !pode_melhorar(caixas, estado.proxima, estado.restante, estado.frete,
                               melhor.frete)) {
                pilha.pop_back();
                break;
            }

            const Caixa& caixa = caixas[estado.proxima];
            estado.etapa = Etapa::excluir;
            if (caixa.peso <= estado.restante) {
                escolhas[caixa.indice] = 1;
                pilha.push_back({estado.proxima + 1, estado.restante - caixa.peso,
                                 estado.frete + caixa.frete});
            }
            break;
        }
        case Etapa::excluir:
            escolhas[caixas[estado.proxima].indice] = 0;
            estado.etapa = Etapa::retorno;
            pilha.push_back({estado.proxima + 1, estado.restante, estado.frete});
            break;
        case Etapa::retorno:
            pilha.pop_back();
            break;
        }
    }

    return melhor;
}

void validar(const Instancia& instancia, const Solucao& solucao) {
    if (solucao.escolhas.size() != instancia.caixas.size()) {
        throw std::logic_error("O vetor de escolhas tem tamanho incorreto.");
    }
    Inteiro restante = instancia.capacidade;
    Inteiro frete = 0;
    for (const Caixa& caixa : instancia.caixas) {
        const std::uint8_t escolha = solucao.escolhas[caixa.indice];
        if (escolha > 1) {
            throw std::logic_error("O vetor de escolhas deve ser binario.");
        }
        if (escolha == 1) {
            if (caixa.peso > restante) {
                throw std::logic_error("A solucao reconstruida excede a capacidade.");
            }
            restante -= caixa.peso;
            frete += caixa.frete;
        }
    }
    if (instancia.capacidade - restante != solucao.peso || frete != solucao.frete) {
        throw std::logic_error("A solucao reconstruida e inconsistente.");
    }
}

struct Medicao {
    Solucao solucao;
    double tempo_us;
};

Medicao medir(const Instancia& instancia, Metodo metodo) {
    using Relogio = std::chrono::steady_clock;
    const auto inicio = Relogio::now();
    Solucao solucao = resolver(instancia, metodo);
    const auto fim = Relogio::now();
    validar(instancia, solucao);
    const auto duracao = std::chrono::duration<double, std::micro>(fim - inicio);
    return {std::move(solucao), duracao.count()};
}

void conferir_otimo(const Medicao& backtracking, const Medicao& branch_and_bound) {
    if (backtracking.solucao.frete != branch_and_bound.solucao.frete) {
        throw std::logic_error("Os metodos encontraram valores otimos diferentes.");
    }
}

Instancia ler_instancia(std::istream& entrada) {
    Inteiro n = 0;
    Instancia instancia{};
    if (!(entrada >> n >> instancia.capacidade) || n < 0 || instancia.capacidade < 0) {
        throw std::invalid_argument("Informe N e W como inteiros nao negativos.");
    }
    if (static_cast<std::uint64_t>(n) > instancia.caixas.max_size()) {
        throw std::invalid_argument("Quantidade de caixas fora do intervalo suportado.");
    }
    const auto quantidade = static_cast<std::size_t>(n);
    Inteiro frete_total = 0;
    for (std::size_t i = 0; i < quantidade; ++i) {
        Caixa caixa{0, 0, i};
        if (!(entrada >> caixa.peso >> caixa.frete) || caixa.peso <= 0 || caixa.frete <= 0) {
            throw std::invalid_argument("Informe N pares de peso e frete inteiros positivos.");
        }
        if (caixa.frete > maximo - frete_total) {
            throw std::invalid_argument("A soma dos fretes excede o limite de 64 bits.");
        }
        frete_total += caixa.frete;
        instancia.caixas.push_back(caixa);
    }
    if (!(entrada >> std::ws).eof()) {
        throw std::invalid_argument("Ha dados extras depois das N caixas.");
    }
    return instancia;
}

void exibir(std::string_view nome, const Medicao& medida) {
    const Solucao& solucao = medida.solucao;
    std::cout << nome << '\n'
              << "frete: " << solucao.frete << '\n'
              << "peso: " << solucao.peso << '\n'
              << "x:";
    for (std::uint8_t escolha : solucao.escolhas) {
        std::cout << ' ' << static_cast<int>(escolha);
    }
    std::cout << '\n' << "caixas:";
    for (std::size_t i = 0; i < solucao.escolhas.size(); ++i) {
        if (solucao.escolhas[i] == 1) {
            std::cout << ' ' << i + 1;
        }
    }
    std::cout << '\n' << "nos: " << solucao.nos
              << '\n' << "tempo_us: " << medida.tempo_us << '\n';
}

Instancia instancia_aleatoria(std::size_t n, std::mt19937& sorteio) {
    Instancia instancia{};
    Inteiro peso_total = 0;
    for (std::size_t i = 0; i < n; ++i) {
        const Inteiro peso = 1 + static_cast<Inteiro>(sorteio() % 100);
        const Inteiro frete = 1 + static_cast<Inteiro>(sorteio() % 100);
        instancia.caixas.push_back({peso, frete, i});
        peso_total += peso;
    }
    instancia.capacidade = peso_total * 35 / 100;
    return instancia;
}

Instancia instancia_adversarial(std::size_t n) {
    Instancia instancia{static_cast<Inteiro>(n + 1), {}};
    for (std::size_t i = 0; i < n; ++i) {
        instancia.caixas.push_back({2, 2, i});
    }
    return instancia;
}

void comparar(std::string_view nome, const Instancia& instancia) {
    constexpr std::size_t repeticoes = 5;
    std::array<double, repeticoes> tempos_bt{};
    std::array<double, repeticoes> tempos_bb{};
    Inteiro otimo = 0;
    std::uint64_t nos_bt = 0;
    std::uint64_t nos_bb = 0;
    for (std::size_t i = 0; i < repeticoes; ++i) {
        const bool bt_primeiro = i % 2 == 0;
        const Metodo primeiro = bt_primeiro ? Metodo::backtracking : Metodo::branch_and_bound;
        const Metodo segundo = bt_primeiro ? Metodo::branch_and_bound : Metodo::backtracking;
        const Medicao a = medir(instancia, primeiro);
        const Medicao b = medir(instancia, segundo);
        const Medicao& bt = bt_primeiro ? a : b;
        const Medicao& bb = bt_primeiro ? b : a;
        conferir_otimo(bt, bb);
        tempos_bt[i] = bt.tempo_us;
        tempos_bb[i] = bb.tempo_us;
        otimo = bt.solucao.frete;
        nos_bt = bt.solucao.nos;
        nos_bb = bb.solucao.nos;
    }

    std::sort(tempos_bt.begin(), tempos_bt.end());
    std::sort(tempos_bb.begin(), tempos_bb.end());
    std::cout << nome << ',' << instancia.caixas.size() << ',' << instancia.capacidade
              << ',' << repeticoes << ',' << otimo << ',' << nos_bt << ','
              << tempos_bt[repeticoes / 2] << ',' << nos_bb << ','
              << tempos_bb[repeticoes / 2] << '\n';
}

void executar_benchmark() {
    std::cout << "cenario,n,capacidade,repeticoes,otimo,nos_bt,tempo_bt_us,nos_bb,tempo_bb_us\n";
    comparar("classico", {50, {{10, 60, 0}, {20, 100, 1}, {30, 120, 2}}});

    std::mt19937 sorteio(2026);
    for (std::size_t n : std::array<std::size_t, 4>{12, 16, 20, 24}) {
        comparar("aleatorio", instancia_aleatoria(n, sorteio));
    }
    for (std::size_t n : std::array<std::size_t, 3>{12, 16, 20}) {
        comparar("adversarial", instancia_adversarial(n));
    }
}

}  // namespace

int main(int argc, char* argv[]) {
    try {
        std::cout << std::fixed << std::setprecision(3);
        if (argc == 1) {
            const Instancia instancia = ler_instancia(std::cin);
            const Medicao bt = medir(instancia, Metodo::backtracking);
            const Medicao bb = medir(instancia, Metodo::branch_and_bound);
            conferir_otimo(bt, bb);
            exibir("Backtracking", bt);
            std::cout << '\n';
            exibir("Branch-and-Bound", bb);
        } else if (argc == 2 && std::string_view(argv[1]) == "--benchmark") {
            executar_benchmark();
        } else if (argc == 2 && std::string_view(argv[1]) == "--help") {
            std::cout << "Uso: mochila < instancia.txt | mochila --benchmark\n"
                      << "Entrada: N W, seguidos de N pares peso frete.\n";
        } else {
            throw std::invalid_argument("Argumentos invalidos. Use --help.");
        }
        return 0;
    } catch (const std::exception& erro) {
        std::cerr << "Erro: " << erro.what() << '\n';
        return 1;
    }
}
