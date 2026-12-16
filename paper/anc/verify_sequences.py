#!/usr/bin/env python3
"""
100% Deterministic, Zero-Probability, Offline Verification of ALL Seven Finite
Ranges in Paper III:
  1. Fibonacci F_n (1 <= n <= 498):        powerful <=> n in {1, 2, 6, 12}
  2. Lucas L_n (1 <= n <= 492):            powerful <=> n in {1, 3}
  3. Pell P_n (1 <= n <= 563):             powerful <=> n in {1, 7}
  4. Half-Pell-Lucas H_n (1 <= n <= 551):  powerful <=> n = 1 (and Q_n = 2 H_n never powerful)
  5. Pell-3 y^2 - 3 x^2 = 1 (1 <= n <= 114): x_n powerful <=> n in {1, 2}; y_n never powerful
  6. Wagstaff W_p = (2^p + 1)/3 (odd primes 3 <= p <= 283): never 3-full
  7. Decimal repunits R_n(10) = (10^n - 1)/9 (2 <= n <= 36): never powerful

Zero probabilistic primality tests:
  - Every prime p < 3,317,044,064,679,887,385,961,981 is proved prime deterministically
    by 13-base Miller-Rabin (Sorenson & Webster, Math. Comp. 86 (2017), 985-1003, psi_13).
  - Every larger prime witness (32 primes up to 161 digits) is proved prime
    deterministically with zero recursion via Pocklington (N - 1) or combined
    Pocklington + Morrison (N +- 1) certificates whose auxiliary primes all lie
    below the Sorenson-Webster bound.
  - The 200-digit term P_523 is proved non-powerful deterministically with zero
    recursion via the Cube-Root Non-Powerfulness Criterion: P_523 is not a perfect
    square, and combined Pocklington + Morrison restricts every prime divisor r | P_523
    to r = 1 (mod F1), r = +-1 (mod F2) with L = lcm(F1, F2) > P_523^(1/3), while the
    unique CRT solution r0 in (1, L) does not divide P_523.

Standard library only. Runs offline in < 2 seconds.
"""
import math, time

SW_LIMIT = 3317044064679887385961981  # Sorenson-Webster (2017) deterministic 13-base MR bound (psi_13)
MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)

FACTOR_WITNESSES = {
    'F_191': 4870723671313,
    'F_271': 449187076348273,
    'F_274': 541721291,
    'F_277': 505471005740691524853293621,
    'F_397': 135263838653434038307643992992133441,
    'F_467': 73330281865487664068079924400662001093,
    'F_491': 141600090215093,
    'H_137': 21010047311639,
    'H_157': 6478017079412161,
    'H_197': 348192387929766089,
    'H_227': 27546416882718031,
    'H_256': 7460967982148609,
    'H_271': 2917769957992500937267436484360097240551549159647,
    'H_277': 2374496525874348241,
    'H_281': 54428513228236769441,
    'H_283': 509380914481,
    'H_293': 354695844985726511,
    'H_317': 3619873872161,
    'H_337': 18119869868777,
    'H_347': 273936037241137114147387971552937,
    'H_373': 27086267534378529930430510949664212201,
    'H_389': 60698810318320407983,
    'H_433': 4779010088401,
    'H_547': 1438015803238566211029732629211320981700255646511364607048602735073,
    'H_563': 3268953840330993383,
    'L_137': 541721291,
    'L_197': 31498587119111339,
    'L_211': 33128448586319,
    'L_317': 4014648883841,
    'L_349': 81922033248592814089,
    'L_389': 3904919893017807509,
    'L_397': 138787200818838488796281,
    'L_461': 2757586237369,
    'P_149': 15258494974757,
    'P_239': 13254160178272908550745686153,
    'P_241': 237228741063949448208613,
    'P_263': 28492212829,
    'P_311': 114360807056875248422118353,
    'P_313': 9356407168128590743006021596902399721080117,
    'P_421': 1081818484868497,
    'P_433': 1505151159771736733,
    'P_487': 150067795489,
    'W_103': 415141630193,
    'W_151': 18717738334417,
    'W_179': 58745093521,
    'W_197': 197002597249,
    'W_257': 37239639534523,
    'W_269': 424255915796187428893811,
    'W_277': 25792643401363,
    'x3_103': 123601,
    'y3_80': 7845121,
}

DETERMINISTIC_CERTS = {
    505471005740691524853293621: ('pock', [[2, 2, 2], [5, 1, 3], [277, 1, 2], [42996059, 1, 2], [2122060855479967, 1, 2]], [], None),
    114360807056875248422118353: ('pock', [[2, 4, 3], [311, 1, 2], [585163, 1, 2], [4718317, 1, 2]], [], None),
    1066340417491710595814572169: ('pock', [[2, 3, 3], [11, 1, 2], [89, 1, 2], [131, 1, 2], [199, 1, 2], [521, 1, 2], [2081, 1, 2]], [], None),
    19134702400093278081449423917: ('pock', [[2, 2, 2], [3, 1, 2], [67, 1, 2], [139, 1, 2], [461, 1, 2], [691, 1, 2], [1597, 1, 2], [3571, 1, 2]], [], None),
    13254160178272908550745686153: ('pock', [[2, 3, 5], [3, 1, 2], [17, 1, 2], [239, 1, 2], [135923375361728900553221, 1, 2]], [], None),
    845100400152152934331135470251: ('pock', [[2, 1, 2], [5, 3, 3], [11, 1, 3], [31, 1, 3], [41, 1, 3], [101, 1, 2], [251, 1, 3], [601, 1, 3], [1801, 1, 3]], [], None),
    273936037241137114147387971552937: ('pock', [[2, 3, 5], [3, 1, 2], [19, 2, 2], [347, 1, 2], [7039, 1, 2], [12944649194190136049603, 1, 2]], [], None),
    4125636888562548868221559797461449: ('pock', [[2, 3, 37], [3, 1, 3], [7, 1, 2], [23, 1, 2], [31, 2, 2], [41, 1, 2], [43, 1, 2], [89, 1, 2], [199, 1, 2], [353, 1, 2], [5741, 1, 2]], [], None),
    135263838653434038307643992992133441: ('pock', [[2, 6, 31], [3, 2, 3], [5, 1, 2], [397, 1, 2], [701, 1, 2], [682427, 1, 2], [326598499, 1, 2]], [], None),
    4760981394323203445293052612223893281: ('pock', [[2, 5, 19], [3, 2, 2], [5, 1, 2], [7, 1, 2], [11, 1, 2], [17, 1, 2], [97, 1, 2], [239, 1, 2], [577, 1, 2], [1153, 1, 2], [1471, 1, 2]], [], None),
    73330281865487664068079924400662001093: ('pock', [[2, 2, 2], [3, 1, 3], [22381, 1, 2], [480517, 1, 2], [1866467, 1, 2], [304434276389711980649, 1, 2]], [], None),
    27086267534378529930430510949664212201: ('pock', [[2, 3, 3], [5, 2, 2], [373, 1, 2], [6577, 1, 2], [10182331, 1, 2], [346812307, 1, 2]], [], None),
    56713727820156410577229101238628035243: ('pock', [[2, 1, 2], [3, 2, 3], [7, 2, 3], [19, 1, 3], [43, 1, 3], [73, 1, 3], [127, 1, 2], [337, 1, 3], [5419, 1, 3], [92737, 1, 3]], [], None),
    161733217200188571081311986634082331709: ('pock', [[2, 2, 2], [7, 1, 2], [29, 1, 2], [41, 1, 2], [103, 1, 2], [409, 1, 2], [1549, 1, 2], [15607, 1, 2], [29201, 1, 2]], [], None),
    9356407168128590743006021596902399721080117: ('pock', [[2, 2, 2], [43, 1, 2], [270437, 1, 2], [11602889, 1, 2], [88638547, 1, 2]], [], None),
    2917769957992500937267436484360097240551549159647: ('comb', [[2, 1, 5], [271, 1, 2], [311, 1, 2], [106669, 1, 2], [542537, 1, 2], [31424711, 1, 2]], [[2, 5], [3, 2], [7, 2], [11, 1], [13, 1]], [1, -1]),
    62357403192785191176690552862561408838653121833643: ('pock', [[2, 1, 2], [167, 1, 2], [499, 1, 3], [1163, 1, 3], [2657, 1, 3], [155377, 1, 3], [13455809771, 1, 3]], [], None),
    1046183622564446793972631570534611069350392574077339085483: ('pock', [[2, 1, 2], [11, 1, 3], [31, 1, 3], [191, 1, 2], [2281, 1, 3], [174763, 1, 3], [524287, 1, 3], [420778751, 1, 3], [30327152671, 1, 3]], [], None),
    267823007376498379256993682056860433753700498963798805883563: ('pock', [[2, 1, 2], [3, 2, 3], [7, 1, 3], [19, 1, 3], [23, 1, 3], [67, 1, 3], [73, 1, 3], [89, 1, 3], [199, 1, 2], [683, 1, 3], [5347, 1, 3], [20857, 1, 3], [153649, 1, 3], [599479, 1, 3]], [], None),
    123426017006182806728593424683999798008235734137469123231828679: ('pock', [[2, 1, 3], [3, 1, 2], [7, 1, 2], [163, 1, 2], [199, 1, 2], [487, 1, 2], [32887, 1, 2], [47791, 1, 2], [7761799, 1, 2], [610924681, 1, 2]], [], None),
    2964793555272799671946653940160950323792169332712780937764687561: ('pock', [[2, 3, 23], [3, 2, 3], [5, 1, 2], [7, 2, 2], [11, 1, 2], [13, 2, 2], [83, 1, 2], [113, 1, 2], [167, 1, 2], [239, 1, 2], [251, 1, 2], [337, 1, 2], [4663, 1, 2], [45697, 1, 2], [75937, 1, 2]], [], None),
    258899611203303418721656157249445530046830073044201152332257717521: ('pock', [[2, 4, 7], [3, 2, 2], [5, 1, 3], [79, 1, 2], [233, 1, 2], [313, 1, 2], [521, 1, 2], [859, 1, 2], [11617, 1, 2], [90481, 1, 2], [135721, 1, 2], [7636481, 1, 2]], [], None),
    1438015803238566211029732629211320981700255646511364607048602735073: ('pock', [[2, 5, 5], [3, 1, 3], [433, 1, 2], [467, 1, 2], [547, 1, 2], [329969, 1, 2], [18556054594079, 1, 2], [529618167688763, 1, 2]], [], None),
    677413820257085084326543915514677342490435733542987756429585398537901: ('pock', [[2, 2, 2], [5, 2, 2], [7, 1, 2], [29, 1, 2], [31, 2, 2], [41, 1, 2], [79, 1, 2], [197, 1, 2], [199, 1, 2], [239, 1, 2], [269, 1, 2], [599, 1, 2], [6481, 1, 2], [62791, 1, 2], [238321, 1, 2]], [], None),
    4556285254333448771505063529048046595645004014152457191808671945330235841: ('pock', [[2, 6, 31], [3, 2, 2], [5, 1, 2], [7, 1, 2], [11, 1, 2], [17, 1, 2], [41, 1, 2], [97, 1, 2], [191, 1, 2], [193, 1, 2], [577, 1, 2], [761, 1, 2], [1153, 1, 2], [9311, 1, 2], [13729, 1, 2], [665857, 1, 2]], [], None),
    59242995313457729780510823767354730798286848921481374874264534705573628371: ('pock', [[2, 1, 2], [3, 1, 5], [5, 1, 2], [7, 1, 2], [43, 1, 2], [47, 1, 2], [89, 1, 2], [199, 1, 2], [263, 1, 2], [307, 1, 2], [353, 1, 2], [881, 1, 2], [967, 1, 2], [2191261, 1, 2], [93058241, 1, 2]], [], None),
    475420437734698220747368027166749382927701417016557193662268716376935476241: ('pock', [[2, 4, 7], [3, 3, 2], [5, 1, 2], [11, 1, 2], [17, 1, 2], [19, 1, 3], [31, 1, 2], [41, 1, 2], [61, 1, 2], [107, 1, 2], [181, 1, 2], [359, 1, 2], [541, 1, 2], [2521, 1, 2], [109441, 1, 2], [10783342081, 1, 2]], [], None),
    529892711006095621792039556787784670197112759029534506620905162834769955134424689676262369: ('pock', [[2, 5, 13], [3, 4, 3], [7, 1, 2], [11, 1, 2], [17, 1, 2], [19, 1, 2], [23, 1, 2], [53, 1, 2], [107, 1, 2], [109, 1, 2], [431, 1, 2], [1291, 1, 2], [1721, 1, 2], [5779, 1, 2], [6263, 1, 2], [6709, 1, 2], [103681, 1, 2], [144481, 1, 2]], [], None),
    1387277127804783827114186103186246392258450358171783690079918032136025225954602593712568353: ('pock', [[2, 5, 5], [3, 4, 2], [7, 1, 2], [17, 1, 2], [19, 1, 2], [23, 1, 2], [29, 1, 2], [53, 1, 2], [107, 1, 2], [109, 1, 2], [5779, 1, 2], [6263, 1, 2], [18229, 1, 2], [103681, 1, 2], [3010349, 1, 2], [11128427, 1, 2]], [], None),
    3061719992484545030554313848083717208111285432353738497131674799321571238149015933442805665949: ('pock', [[2, 2, 2], [3, 1, 3], [7, 2, 2], [11, 1, 2], [13, 1, 2], [19, 1, 2], [29, 1, 2], [31, 1, 2], [47, 1, 2], [101, 1, 2], [151, 1, 2], [181, 1, 2], [223, 1, 2], [281, 1, 2], [449, 1, 2], [541, 1, 2], [2207, 1, 2], [12301, 1, 2], [14503, 1, 2], [18451, 1, 2], [221401, 1, 2]], [], None),
    118119373866262081485223899617886417593271902402645222441921910431040354300019446804767966058309121: ('pock', [[2, 9, 7], [3, 1, 5], [5, 1, 2], [17, 1, 2], [257, 1, 2], [577, 1, 2], [773, 1, 2], [1409, 1, 2], [11437, 1, 2], [11777, 1, 2], [34057, 1, 2], [54437, 1, 2], [665857, 1, 2], [2393857, 1, 2], [2448769, 1, 2]], [], None),
    70393657629419512300176098237919643553997207020010109405976727793670773944409421814790772590069113145391735749901577009096149305609025491601824219052328961940201: ('pock', [[2, 3, 3], [5, 2, 3], [7, 2, 2], [13, 2, 2], [29, 1, 2], [31, 2, 2], [41, 1, 2], [71, 1, 2], [239, 1, 2], [269, 1, 2], [421, 1, 2], [3361, 1, 2], [4663, 1, 2], [45697, 1, 2], [17934071, 1, 2], [18129121, 1, 2], [1800193921, 1, 2], [45235081813, 1, 2], [602905829188321, 1, 2]], [], None),
    54971607658948646301386783144964782698772613513307493180078896702918825851648683235325858118170150873214978343601463118106546653220435805362395962991295556488036606954237309847762149971207793263738989: ('cbrt', [[2, 2, 2], [7, 1, 2], [199, 1, 2], [263, 1, 2], [13921, 1, 2], [5806729, 1, 2], [69783437, 1, 2]], [[2, 1], [3, 1], [5, 1], [173, 1], [197, 1], [523, 1], [1049, 1], [4177, 1], [20357, 1], [41761, 1], [67073, 1], [135193, 1], [1235593, 1], [6948763, 1], [3525458899, 1]], [2, -2]),
}

def is_prime_deterministic_sw(n):
    """100% deterministic primality test for n < SW_LIMIT (Sorenson-Webster 2017)."""
    assert n < SW_LIMIT, f"n={n} exceeds Sorenson-Webster deterministic bound!"
    if n < 2:
        return False
    for p in MR_BASES:
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in MR_BASES:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True

def jacobi(a, n):
    a %= n
    t = 1
    while a != 0:
        while (a & 1) == 0:
            a >>= 1
            if n % 8 in (3, 5):
                t = -t
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            t = -t
        a %= n
    return t if n == 1 else 0

def lucas_U(n, P, Q, mod):
    if n == 0:
        return 0
    U, V, Qk = 1, P % mod, Q % mod
    D = (P * P - 4 * Q) % mod
    inv2 = (mod + 1) // 2
    for bit in bin(n)[3:]:
        U = (U * V) % mod
        V = (V * V - 2 * Qk) % mod
        Qk = (Qk * Qk) % mod
        if bit == "1":
            U, V = ((P * U + V) * inv2) % mod, ((D * U + P * V) * inv2) % mod
            Qk = (Qk * Q) % mod
    return U

VERIFIED_BIG_PRIMES = set()
VERIFIED_NONPOWERFUL_CBRT = set()

def verify_all_embedded_certificates():
    """Deterministically verify every embedded Pocklington / Morrison / Cube-Root certificate."""
    for N, (mode, pm1, pp1, morr) in DETERMINISTIC_CERTS.items():
        assert N > 3 and (N & 1) == 1
        F1 = 1
        for q, e, a in pm1:
            assert is_prime_deterministic_sw(q)
            assert (N - 1) % (q ** e) == 0
            assert pow(a, N - 1, N) == 1
            assert math.gcd(pow(a, (N - 1) // q, N) - 1, N) == 1
            F1 *= q ** e
        if mode == "pock":
            assert F1 * F1 > N
            VERIFIED_BIG_PRIMES.add(N)
            continue
        # Combined Pocklington + Morrison (N - 1 and N + 1)
        P, Q = morr
        D = P * P - 4 * Q
        assert D != 0 and math.gcd(N, abs(2 * Q * D)) == 1
        assert jacobi(D, N) == -1
        assert lucas_U(N + 1, P, Q, N) == 0
        F2 = 1
        for q, e in pp1:
            assert is_prime_deterministic_sw(q)
            assert (N + 1) % (q ** e) == 0
            assert math.gcd(lucas_U((N + 1) // q, P, Q, N), N) == 1
            F2 *= q ** e
        assert math.gcd(F1, F2) == 2 and (F1 % 2 == 0) and (F2 % 2 == 0)
        L = (F1 * F2) // 2
        # Unique solution r0 in [1, L) to r0 = 1 (mod F1), r0 = -1 (mod F2):
        k = (-pow(F1 // 2, -1, F2 // 2)) % (F2 // 2)
        r0 = 1 + k * F1
        assert 1 <= r0 < L and r0 % F1 == 1 and r0 % F2 == F2 - 1
        assert r0 == 1 or (N % r0 != 0)
        if mode == "comb":
            assert L * L > N
            VERIFIED_BIG_PRIMES.add(N)
        elif mode == "cbrt":
            assert L ** 3 > N and math.isqrt(N) ** 2 != N
            VERIFIED_NONPOWERFUL_CBRT.add(N)
        else:
            raise AssertionError(f"Unknown mode {mode}")

def is_prime_certified(p):
    if p < SW_LIMIT:
        return is_prime_deterministic_sw(p)
    return p in VERIFIED_BIG_PRIMES

# Sieve small primes up to 200,000
N_SIEVE = 200000
_sieve = bytearray([1]) * (N_SIEVE + 1)
_sieve[0] = _sieve[1] = 0
for _i in range(2, int(N_SIEVE ** 0.5) + 1):
    if _sieve[_i]:
        _sieve[_i * _i : N_SIEVE + 1 : _i] = bytearray(len(range(_i * _i, N_SIEVE + 1, _i)))
SMALL_PRIMES = [i for i in range(2, N_SIEVE + 1) if _sieve[i]]

def pollard_pm1(n, B=50000):
    a = 2
    for p in SMALL_PRIMES:
        if p > B:
            break
        pe = p
        while pe * p <= B:
            pe *= p
        a = pow(a, pe, n)
    g = math.gcd(a - 1, n)
    return g if 1 < g < n else None

def pollard_rho(n, max_iters=60000):
    if n % 2 == 0:
        return 2
    for c in range(1, 15):
        x = y = 2
        d = q = r = 1
        it = 0
        while d == 1 and it < max_iters:
            x = y
            for _ in range(r):
                y = (y * y + c) % n
            k = 0
            while k < r and d == 1 and it < max_iters:
                ys = y
                st = min(128, r - k)
                for _ in range(st):
                    y = (y * y + c) % n
                    q = (q * abs(x - y)) % n
                    it += 1
                d = math.gcd(q, n)
                k += st
            r <<= 1
        if d == n:
            while True:
                ys = (ys * ys + c) % n
                d = math.gcd(abs(x - ys), n)
                if d > 1:
                    break
        if 1 < d < n:
            return d
    return None

def find_certified_prime_factor(n):
    if is_prime_certified(n):
        return n
    f = pollard_pm1(n) or pollard_rho(n)
    if not f:
        return None
    a, b = min(f, n // f), max(f, n // f)
    return find_certified_prime_factor(a) or find_certified_prime_factor(b)

def certify_powerful_sequence(name, prefix, seq, lim, expected_powerful):
    witness = {}
    powerful = []
    for n in range(1, lim + 1):
        val = seq[n]
        if val <= 1:
            powerful.append(n)
            continue
        if val in VERIFIED_NONPOWERFUL_CBRT:
            witness[n] = ("cbrt", val)
            continue
        found = None
        # 1. Small primes trial division
        rem = val
        for p in SMALL_PRIMES:
            if p * p > rem:
                break
            if rem % p == 0:
                rem //= p
                if rem % p != 0:
                    found = p
                    break
                while rem % p == 0:
                    rem //= p
        if found is None and rem == 1:
            powerful.append(n)
            continue
        # 2. Reuse certified prime witnesses from divisors d | n
        if found is None:
            for d in range(2, n):
                if n % d == 0 and d in witness and isinstance(witness[d], int):
                    p = witness[d]
                    if val % p == 0 and val % (p * p) != 0:
                        found = p
                        break
        # 3. Embedded factor witness
        if found is None and f"{prefix}_{n}" in FACTOR_WITNESSES:
            p = FACTOR_WITNESSES[f"{prefix}_{n}"]
            assert is_prime_certified(p) and val % p == 0 and val % (p * p) != 0
            found = p
        # 4. Certified remainder or Pollard factorization
        if found is None:
            p = find_certified_prime_factor(rem)
            if p is not None and val % (p * p) != 0:
                found = p
        assert found is not None, f"Failed to deterministically certify {prefix}_{n}!"
        assert is_prime_certified(found) and val % found == 0 and val % (found * found) != 0
        witness[n] = found
    assert powerful == expected_powerful, f"{name}: expected {expected_powerful}, got {powerful}"
    print(f"  {name:24s} (1..{lim:3d}): 100% DETERMINISTICALLY CERTIFIED! powerful = {powerful}")

def main():
    t0 = time.perf_counter()
    verify_all_embedded_certificates()
    print(f"Embedded certificates verified: {len(VERIFIED_BIG_PRIMES)} deterministic primes + {len(VERIFIED_NONPOWERFUL_CBRT)} cube-root non-powerful (0 probabilistic tests!)")

    F, L = [0, 1], [2, 1]
    for _ in range(505):
        F.append(F[-1] + F[-2])
        L.append(L[-1] + L[-2])
    P, H = [0, 1], [1, 1]
    for _ in range(570):
        P.append(2 * P[-1] + P[-2])
        H.append(2 * H[-1] + H[-2])
    x3, y3 = [0, 1], [1, 2]
    for _ in range(120):
        y3.append(2 * y3[-1] + 3 * x3[-1])
        x3.append(y3[-2] + 2 * x3[-1])

    certify_powerful_sequence("Fibonacci F_n", "F", F, 498, [1, 2, 6, 12])
    certify_powerful_sequence("Lucas L_n", "L", L, 492, [1, 3])
    certify_powerful_sequence("Pell P_n", "P", P, 563, [1, 7])
    certify_powerful_sequence("Half-Pell-Lucas H_n", "H", H, 551, [1])
    certify_powerful_sequence("Pell-3 x_n", "x3", x3, 114, [1, 2])
    certify_powerful_sequence("Pell-3 y_n", "y3", y3, 114, [])

    # 6. Wagstaff W_p = (2^p + 1)/3 for all odd primes 3 <= p <= 283 (NEVER 3-full!)
    wag_primes = [p for p in SMALL_PRIMES if 3 <= p <= 283]
    for p in wag_primes:
        W = (2 ** p + 1) // 3
        found = None
        rem = W
        for q in SMALL_PRIMES:
            if q * q * q > rem:
                break
            if rem % q == 0:
                e = 0
                while rem % q == 0:
                    rem //= q
                    e += 1
                if e < 3:
                    found = q
                    break
        if found is None and f"W_{p}" in FACTOR_WITNESSES:
            q = FACTOR_WITNESSES[f"W_{p}"]
            assert is_prime_certified(q) and W % q == 0 and W % (q ** 3) != 0
            found = q
        if found is None:
            q = find_certified_prime_factor(rem)
            if q is not None and W % (q ** 3) != 0:
                found = q
        assert found is not None and is_prime_certified(found) and W % found == 0 and W % (found ** 3) != 0
    print(f"  Wagstaff W_p (odd p<=283, {len(wag_primes)} primes): 100% DETERMINISTICALLY CERTIFIED! 3-full = []")

    # 7. Decimal repunits R_n(10) = (10^n - 1)/9 for 2 <= n <= 36 (NEVER powerful!)
    for n in range(2, 37):
        R = (10 ** n - 1) // 9
        found = None
        rem = R
        for q in SMALL_PRIMES:
            if q * q > rem:
                break
            if rem % q == 0:
                rem //= q
                if rem % q != 0:
                    found = q
                    break
                while rem % q == 0:
                    rem //= q
        if found is None:
            q = find_certified_prime_factor(rem)
            assert q is not None and R % (q * q) != 0
            found = q
        assert is_prime_certified(found) and R % found == 0 and R % (found * found) != 0
    print(f"  Decimal repunits R_n(10) (2..36): 100% DETERMINISTICALLY CERTIFIED! powerful = []")
    print(f"ALL SEVEN FINITE CERTIFICATIONS PASSED DETERMINISTICALLY in {time.perf_counter() - t0:.2f} s!")

if __name__ == "__main__":
    main()
