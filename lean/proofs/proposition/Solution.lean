import Target

/-!
Lower bound for the mixed power sum of `φ`, `ψ` and `σ`.

Write `a = φ n`, `b = ψ n`, `c = σ n` and `k = i + 1`. Over the prime factors of `n`,
`φ n = m * ∏ (p - 1)`, `ψ n = m * ∏ (p + 1)` and `n = m * ∏ p` with `m = ∏ p ^ (e_p - 1)`.
Induction over the prime factors gives `ψ n ≥ n + 1` and `φ n + ψ n ≥ 2 n`, and `ψ n ≤ σ n`
because `σ` is multiplicative. Since the sum only grows with `c ≥ b`, it is at least
`2 (b a ^ k + b ^ k (a + b))`. The remaining two-variable bound follows from the
tangent-line inequality for `t ↦ t ^ k`, split by whether `b ≤ 2 n`.
-/

open Finset

/-- Tangent-line inequality for `t ↦ t ^ (j + 1)` on the nonnegative reals. -/
theorem mps_tangent (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (j : ℕ) :
    y ^ (j + 1) + ((j : ℝ) + 1) * y ^ j * (x - y) ≤ x ^ (j + 1) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have h1 : 0 ≤ x * (x ^ (j + 1) - (y ^ (j + 1) + ((j : ℝ) + 1) * y ^ j * (x - y))) :=
      mul_nonneg hx (by linarith)
    have h2 : 0 ≤ ((j : ℝ) + 1) * y ^ j * (x - y) ^ 2 := by positivity
    have e : x ^ (j + 1 + 1) - (y ^ (j + 1 + 1) + (((j + 1 : ℕ) : ℝ) + 1) * y ^ (j + 1) * (x - y))
        = x * (x ^ (j + 1) - (y ^ (j + 1) + ((j : ℝ) + 1) * y ^ j * (x - y)))
          + ((j : ℝ) + 1) * y ^ j * (x - y) ^ 2 := by
      push_cast; ring
    linarith

/-- `∏ p + 1 ≤ ∏ (p + 1)` over a nonempty set of integers at least two. -/
theorem mps_succ (s : Finset ℕ) (hs : s.Nonempty) :
    (∀ p ∈ s, 2 ≤ p) → (∏ p ∈ s, (p : ℝ)) + 1 ≤ ∏ p ∈ s, ((p : ℝ) + 1) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton q => intro _; simp
  | cons q s hq hs ih =>
    intro h2
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast h2 q (mem_cons_self q s)
    have hs2' : ∀ p ∈ s, (2 : ℝ) ≤ p := fun p hp => by exact_mod_cast h2 p (mem_cons_of_mem hp)
    have ih' := ih fun p hp => h2 p (mem_cons_of_mem hp)
    have hr : 0 ≤ ∏ p ∈ s, (p : ℝ) := prod_nonneg fun p hp => by linarith [hs2' p hp]
    rw [prod_cons, prod_cons]
    nlinarith [mul_le_mul_of_nonneg_left ih' (by linarith : (0 : ℝ) ≤ q + 1)]

/-- `2 ∏ p ≤ ∏ (p - 1) + ∏ (p + 1)` over a set of integers at least two. -/
theorem mps_sum (s : Finset ℕ) :
    (∀ p ∈ s, 2 ≤ p) →
      2 * ∏ p ∈ s, (p : ℝ) ≤ ∏ p ∈ s, ((p : ℝ) - 1) + ∏ p ∈ s, ((p : ℝ) + 1) := by
  induction s using Finset.cons_induction with
  | empty => intro _; norm_num
  | cons q s hq ih =>
    intro h2
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast h2 q (mem_cons_self q s)
    have hs2 : ∀ p ∈ s, 2 ≤ p := fun p hp => h2 p (mem_cons_of_mem hp)
    have hs2' : ∀ p ∈ s, (2 : ℝ) ≤ p := fun p hp => by exact_mod_cast hs2 p hp
    have ih' := ih hs2
    have hXY : ∏ p ∈ s, ((p : ℝ) - 1) ≤ ∏ p ∈ s, ((p : ℝ) + 1) :=
      prod_le_prod₀ (fun p hp => by linarith [hs2' p hp]) (fun p _ => by linarith)
    rw [prod_cons, prod_cons, prod_cons]
    nlinarith [mul_le_mul_of_nonneg_left ih' (by linarith : (0 : ℝ) ≤ q)]

/-- The two-variable bound `b a ^ k + b ^ k (a + b) ≥ (n + 1) (n - 1) ^ k + 2 n (n + 1) ^ k`. -/
theorem mps_f (a b N : ℝ) (i : ℕ) (ha : 0 ≤ a) (hN : 1 ≤ N) (hb : N + 1 ≤ b)
    (hab : 2 * N ≤ a + b) :
    2 * (N + 1) * ((N - 1) ^ (i + 1) + 2 * N * (N + 1) ^ i) ≤
      2 * (b * a ^ (i + 1) + b ^ (i + 1) * (a + b)) := by
  have hb0 : 0 ≤ b := by linarith
  have hw : 0 ≤ N - 1 := by linarith
  have hQ : 0 ≤ (N - 1) ^ i := pow_nonneg hw i
  have hP0 : 0 ≤ (N + 1) ^ i := pow_nonneg (by linarith) i
  have hPQ : (N - 1) ^ i ≤ (N + 1) ^ i := pow_le_pow_left₀ hw (by linarith) i
  have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have e0 : 0 ≤ b * a ^ (i + 1) := mul_nonneg hb0 (pow_nonneg ha _)
  have e1 : b ^ (i + 1) * (2 * N) ≤ b ^ (i + 1) * (a + b) :=
    mul_le_mul_of_nonneg_left hab (pow_nonneg hb0 _)
  rw [pow_succ (N - 1) i]
  rcases le_total b (2 * N) with h | h
  · have hwd : 0 ≤ 2 * N - b := by linarith
    have hak : (2 * N - b) ^ (i + 1) ≤ a ^ (i + 1) := pow_le_pow_left₀ hwd (by linarith) _
    have t1 := mps_tangent b (N + 1) hb0 (by linarith) i
    have t2 := mps_tangent (2 * N - b) (N - 1) hwd hw i
    rw [pow_succ (N + 1) i] at t1
    rw [pow_succ (N - 1) i] at t2
    have s1 : b * (2 * N - b) ^ (i + 1) ≤ b * a ^ (i + 1) := mul_le_mul_of_nonneg_left hak hb0
    have s2 := mul_le_mul_of_nonneg_left t2 hb0
    have s3 := mul_le_mul_of_nonneg_left t1 (by linarith : (0 : ℝ) ≤ 2 * N)
    have h1 : 0 ≤ (b - (N + 1)) * ((N - 1) * (N - 1) ^ i) :=
      mul_nonneg (by linarith) (mul_nonneg hw hQ)
    have h2 : 0 ≤ (b - (N + 1)) * (((i : ℝ) + 1) * (N - 1) ^ i * (2 * N - b)) :=
      mul_nonneg (by linarith) (mul_nonneg (mul_nonneg (by linarith) hQ) hwd)
    have h3 : 0 ≤ (b - (N + 1)) * (((i : ℝ) + 1) * (2 * N) * ((N + 1) ^ i - (N - 1) ^ i)) :=
      mul_nonneg (by linarith) (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
    nlinarith [s1, s2, s3, h1, h2, h3, e1]
  · have g1 : (2 * N) ^ (i + 1) ≤ b ^ (i + 1) := pow_le_pow_left₀ (by linarith) h _
    have t3 := mps_tangent (2 * N) (N + 1) (by linarith) (by linarith) i
    rw [pow_succ (N + 1) i] at t3
    have g3 := mul_le_mul_of_nonneg_left g1 (by linarith : (0 : ℝ) ≤ 2 * N)
    have g5 := mul_le_mul_of_nonneg_left t3 (by linarith : (0 : ℝ) ≤ 2 * N)
    have g2 : 0 ≤ (N - 1) * (2 * N * (((i : ℝ) + 1) * (N + 1) ^ i - (N - 1) ^ i)) :=
      mul_nonneg hw (mul_nonneg (by linarith) (by nlinarith [mul_nonneg hi hP0]))
    have g4 : 0 ≤ (N - 1) * ((2 * N - (N + 1)) * (N - 1) ^ i) :=
      mul_nonneg hw (mul_nonneg (by linarith) hQ)
    nlinarith [g3, g5, g2, g4, e0, e1]

/-- The real-number inequality once `φ`, `ψ`, `n` are written through the prime factors. -/
theorem mps_real (a b c N m X Y r : ℝ) (i : ℕ) (ha : a = m * X) (hb : b = m * Y)
    (hN : N = m * r) (hX : 0 ≤ X) (hm : 1 ≤ m) (hr : 1 ≤ r) (hbc : b ≤ c)
    (hY : r + 1 ≤ Y) (hXY : 2 * r ≤ X + Y) :
    a ^ (i + 1) * (b + c) + b ^ (i + 1) * (a + c) + c ^ (i + 1) * (a + b) ≥
      2 * (N + 1) * ((N - 1) ^ (i + 1) + 2 * N * (N + 1) ^ i) := by
  have hm0 : 0 ≤ m := by linarith
  have ha0 : 0 ≤ a := by rw [ha]; exact mul_nonneg hm0 hX
  have hN1 : 1 ≤ N := by rw [hN]; exact one_le_mul_of_one_le_of_one_le hm hr
  have hb1 : N + 1 ≤ b := by
    rw [hb, hN]; nlinarith [mul_le_mul_of_nonneg_left hY hm0]
  have hab : 2 * N ≤ a + b := by
    rw [ha, hb, hN]; nlinarith [mul_le_mul_of_nonneg_left hXY hm0]
  have hb0 : 0 ≤ b := by linarith
  have key := mps_f a b N i ha0 hN1 hb1 hab
  have p1 : 0 ≤ (a ^ (i + 1) + b ^ (i + 1)) * (c - b) :=
    mul_nonneg (add_nonneg (pow_nonneg ha0 _) (pow_nonneg hb0 _)) (by linarith)
  have p2 : 0 ≤ (c ^ (i + 1) - b ^ (i + 1)) * (a + b) :=
    mul_nonneg (by linarith [pow_le_pow_left₀ hb0 hbc (i + 1)]) (by linarith)
  nlinarith [key, p1, p2]

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn k hk
  dsimp only
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hn0 : n ≠ 0 := by omega
  have hP2 : ∀ p ∈ n.primeFactors, 2 ≤ p := fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have hpos : ∀ p ∈ n.primeFactors, 1 ≤ n.factorization p := fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
  apply mps_real _ _ _ _ (∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p - 1))
    (∏ p ∈ n.primeFactors, ((p : ℝ) - 1)) (∏ p ∈ n.primeFactors, ((p : ℝ) + 1))
    (∏ p ∈ n.primeFactors, (p : ℝ)) i
  · rw [Nat.totient_eq_prod_factorization hn0, Nat.prod_factorization_eq_prod_primeFactors,
      Nat.cast_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    have h1 : 1 ≤ p := by have := hP2 p hp; omega
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub h1, Nat.cast_one]
  · rw [Nat.cast_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun p _ => ?_
    push_cast
    ring
  · have h := Nat.prod_factorization_pow_eq_self hn0
    rw [Nat.prod_factorization_eq_prod_primeFactors] at h
    conv_lhs => rw [← h]
    rw [Nat.cast_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    rw [Nat.cast_pow, ← pow_succ, Nat.sub_add_cancel (hpos p hp)]
  · exact prod_nonneg fun p hp => by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hP2 p hp
      linarith
  · refine one_le_prod₀ fun p hp => one_le_pow₀ ?_
    have : (2 : ℝ) ≤ p := by exact_mod_cast hP2 p hp
    linarith
  · exact one_le_prod₀ fun p hp => by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hP2 p hp
      linarith
  · have hle : (∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) * (p + 1)) ≤
        ArithmeticFunction.sigma 1 n := by
      rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization _
        ArithmeticFunction.isMultiplicative_sigma hn0, Nat.prod_factorization_eq_prod_primeFactors]
      refine prod_le_prod fun p hp => ?_
      rw [ArithmeticFunction.sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)]
      obtain ⟨d, hd⟩ : ∃ d, n.factorization p = d + 1 := ⟨n.factorization p - 1, by
        have := hpos p hp; omega⟩
      rw [hd, Nat.add_sub_cancel, sum_range_succ, sum_range_succ, pow_succ p d]
      nlinarith [Nat.zero_le (∑ x ∈ range d, p ^ x)]
    exact_mod_cast hle
  · exact mps_succ n.primeFactors (Nat.nonempty_primeFactors.mpr (by omega)) hP2
  · exact mps_sum n.primeFactors hP2
