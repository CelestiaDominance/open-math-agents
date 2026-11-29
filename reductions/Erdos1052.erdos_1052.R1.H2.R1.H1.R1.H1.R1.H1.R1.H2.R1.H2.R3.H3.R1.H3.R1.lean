import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1

/-! Bounds on the primes whose successors provide 5 and 7 in Erdős 1052.

Credit: CelestiaDominance. The prime-chain bound is imported from the upstream reduction.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1_H3_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_anti facts master_gen one_add_le_B prime_dvd_prime_pow tail_bound)

def H1 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ),
    64 ≤ a → a % 16 = 8 → a % 48 ≠ 24 → a % 112 ≠ 56 →
    (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
    ({11, 23, 43, 137, 257, 547} : Finset ℕ) ⊆ P →
    (∀ p ∈ P, ¬ 257 ∣ p + 1 ∧ ¬ 547 ∣ p + 1) →
    (2 ^ a + 1) * 2188 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 2187 * (∏ p ∈ P, p) →
    5 ∈ P → 7 ∈ P → 13 ∉ P →
    (∀ q ∈ P, 5 ∣ q + 1 → ¬ 7 ∣ q + 1) →
    (∃ q ∈ P, q ∈ ({19, 29, 59, 79, 89, 109} : Finset ℕ)) → False

def H2 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ),
    64 ≤ a → a % 16 = 8 → a % 48 ≠ 24 → a % 112 ≠ 56 →
    (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
    ({11, 23, 43, 137, 257, 547} : Finset ℕ) ⊆ P →
    (∀ p ∈ P, ¬ 257 ∣ p + 1 ∧ ¬ 547 ∣ p + 1) →
    (2 ^ a + 1) * 2188 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 2187 * (∏ p ∈ P, p) →
    5 ∈ P → 7 ∈ P → 13 ∉ P →
    (∀ q ∈ P, 5 ∣ q + 1 → ¬ 7 ∣ q + 1) →
    (∀ q ∈ P, q ∉ ({19, 29, 59, 79, 89, 109} : Finset ℕ)) →
    (∃ q ∈ P, q ∈ ({41, 83, 167} : Finset ℕ)) → False

theorem strip_forced_balance {a : ℕ} {P : Finset ℕ}
    (hs : ({11, 23, 43, 137, 257, 547} : Finset ℕ) ⊆ P)
    (he : (2 ^ a + 1) * 2188 * (∏ q ∈ P, (q + 1)) =
      2 ^ (a + 1) * 2187 * (∏ q ∈ P, q)) :
    let Q := P \ ({11, 23, 43, 137, 257, 547} : Finset ℕ)
    (2 ^ a + 1) * 8192 * (∏ q ∈ Q, (q + 1)) = 2 ^ (a + 1) * 6939 * (∏ q ∈ Q, q) := by
  let S : Finset ℕ := {11, 23, 43, 137, 257, 547}
  let Q := P \ S
  change (2 ^ a + 1) * 8192 * (∏ q ∈ Q, (q + 1)) =
    2 ^ (a + 1) * 6939 * (∏ q ∈ Q, q)
  have hA : (∏ q ∈ Q, (q + 1)) * (∏ q ∈ S, (q + 1)) = ∏ q ∈ P, (q + 1) :=
    Finset.prod_sdiff hs
  have hB : (∏ q ∈ Q, q) * (∏ q ∈ S, q) = ∏ q ∈ P, q :=
    Finset.prod_sdiff hs
  have sA : (∏ q ∈ S, (q + 1)) = 247243290624 := by decide +kernel
  have sB : (∏ q ∈ S, q) = 209522174917 := by decide +kernel
  rw [← hA, ← hB, sA, sB] at he
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 66036171861)
  calc
    66036171861 * ((2 ^ a + 1) * 8192 * (∏ q ∈ Q, (q + 1))) =
      (2 ^ a + 1) * 2188 * ((∏ q ∈ Q, (q + 1)) * 247243290624) := by ring
    _ = 2 ^ (a + 1) * 2187 * ((∏ q ∈ Q, q) * 209522174917) := he
    _ = 66036171861 * (2 ^ (a + 1) * 6939 * (∏ q ∈ Q, q)) := by ring

theorem successor_three_budget {a : ℕ} {Q : Finset ℕ}
    (hp : ∀ q ∈ Q, q.Prime ∧ q ≠ 3)
    (he : (2 ^ a + 1) * 8192 * (∏ q ∈ Q, (q + 1)) =
      2 ^ (a + 1) * 6939 * (∏ q ∈ Q, q)) :
    ∑ q ∈ Q, (q + 1).factorization 3 ≤ 3 := by
  have hQ0 : (∏ q ∈ Q, q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq => (hp q hq).1.ne_zero
  have hU0 : (∏ q ∈ Q, (q + 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ => by omega
  have hQ : (∏ q ∈ Q, q).factorization 3 = 0 := by
    rw [Nat.factorization_prod_apply (fun q hq => (hp q hq).1.ne_zero)]
    apply Finset.sum_eq_zero
    intro q hq
    exact Nat.factorization_eq_zero_of_not_dvd fun hd =>
      (hp q hq).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp q hq).1).mp hd).symm
  have htwo : (2 ^ (a + 1)).factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun hd =>
      (by decide : ¬ 3 ∣ (2 : ℕ)) (Nat.prime_three.dvd_of_dvd_pow hd)
  have hK : (6939 : ℕ).factorization 3 = 3 := by
    rw [show (6939 : ℕ) = 3 ^ 3 * 257 by decide,
      Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_three,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ (257 : ℕ)), add_zero]
  have h := congrArg (fun t : ℕ => t.factorization 3) he
  rw [Nat.factorization_mul (by positivity : (2 ^ a + 1 : ℕ) * 8192 ≠ 0) hU0,
    Nat.factorization_mul (by positivity : (2 : ℕ) ^ (a + 1) * 6939 ≠ 0) hQ0,
    Nat.factorization_mul (by positivity : (2 : ℕ) ^ (a + 1) ≠ 0) (by decide : (6939 : ℕ) ≠ 0),
    Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_prod_apply (fun q _ => by omega : ∀ q ∈ Q, (q + 1 : ℕ) ≠ 0), htwo, hK, hQ] at h
  omega

theorem nonMersenne_leaf_weight {q i j : ℕ}
    (h5 : q ≠ 5) (h11 : q ≠ 11) (h23 : q ≠ 23)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hj3 : j ≤ 3) (hshape : q + 1 = 2 ^ i * 3 ^ j) :
    (if q = 17 then (12 / 11 : ℚ) else ((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (21 / 20 : ℚ) ^ j := by
  interval_cases j
  · have hi4 : 4 ≤ i := by
      by_contra h
      interval_cases i <;> norm_num at hshape <;> omega
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi4
    norm_num at hshape hpow
    have hq : 47 ≤ q := by omega
    rw [if_neg (by omega)]
    exact (B_anti (a := 47) (by decide) hq).trans (by norm_num)
  · by_cases hq : q = 17
    · simp only [if_pos hq]
      norm_num
    · have hi2 : 2 ≤ i := by
        by_contra h
        have : i = 1 := by omega
        subst i
        norm_num at hshape
        omega
      have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi2
      norm_num at hshape hpow
      have hsmall : 35 ≤ q := by omega
      rw [if_neg hq]
      exact (B_anti (a := 35) (by decide) hsmall).trans (by norm_num)
  · have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi
    norm_num at hshape hpow
    have hq : 53 ≤ q := by omega
    rw [if_neg (by omega)]
    exact (B_anti (a := 53) (by decide) hq).trans (by norm_num)

theorem small_mersenne_candidates {q i : ℕ} (hprime : q.Prime)
    (hq : 5 ≤ q) (hsmall : q < 511) (hshape : q + 1 = 2 ^ i) :
    q = 7 ∨ q = 31 ∨ q = 127 := by
  have hi : 3 ≤ i := by
    by_contra h
    interval_cases i <;> norm_num at hshape <;> omega
  have hi9 : i < 9 := by
    by_contra h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 9 ≤ i by omega)
    norm_num at hpow
    omega
  interval_cases i <;> norm_num at hshape
  · omega
  · have : q = 15 := by omega
    rw [this] at hprime
    norm_num at hprime
  · omega
  · have : q = 63 := by omega
    rw [this] at hprime
    norm_num at hprime
  · omega
  · have : q = 255 := by omega
    rw [this] at hprime
    norm_num at hprime

theorem leaf_shape {q : ℕ} (hp : q.Prime) (h2 : q ≠ 2)
    (hodd : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3) :
    ∃ i : ℕ, 1 ≤ i ∧ q + 1 = 2 ^ i * 3 ^ ((q + 1).factorization 3) := by
  obtain ⟨i, u, hu2, hqu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := q + 1)
    (by omega) 2 (by decide)
  have hu0 : u ≠ 0 := by intro h; simp [h] at hqu
  obtain ⟨j, v, hv3, huv⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by decide)
  have hv1 : v = 1 := by
    by_contra hv
    obtain ⟨c, hc, hcv⟩ := Nat.exists_prime_and_dvd hv
    have hvu : v ∣ u := ⟨3 ^ j, by rw [huv, mul_comm]⟩
    have huq : u ∣ q + 1 := ⟨2 ^ i, by rw [hqu, mul_comm]⟩
    have hc2 : c ≠ 2 := fun r => hu2 (r ▸ hcv.trans hvu)
    have hc3 := hodd c hc hc2 (hcv.trans (hvu.trans huq))
    exact hv3 (hc3 ▸ hcv)
  rw [hv1, mul_one] at huv
  rw [huv] at hqu
  have hi : 1 ≤ i := by
    by_contra h
    have i0 : i = 0 := by omega
    rw [i0, pow_zero, one_mul] at hqu
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two h2
    obtain ⟨l, hl⟩ := (show Odd (3 : ℕ) by decide).pow (n := j)
    omega
  have hf : (q + 1).factorization 3 = j := by
    rw [hqu, Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_three]
    simp [Nat.prime_two.factorization_pow]
  exact ⟨i, hi, hf.symm ▸ hqu⟩

theorem weight_one_le {q : ℕ} (hq : 2 ≤ q) :
    1 ≤ (if q = 5 then 28 / 23 else if q = 7 then 52 / 45 else
      if q = 17 then 12 / 11 else ((q : ℚ) + 1) / ((q : ℚ) - 1)) := by
  by_cases hf : q = 5
  · subst q
    norm_num
  by_cases hg : q = 7
  · subst q
    norm_num
  by_cases he : q = 17
  · subst q
    norm_num
  · rw [if_neg hf, if_neg hg, if_neg he]
    exact (le_add_of_nonneg_right (by positivity : (0 : ℚ) ≤ 1 / q)).trans (one_add_le_B hq)

theorem mersenne_product {M : Finset ℕ} (trialWeight : ℕ → ℚ)
    (weight : ∀ q : ℕ, trialWeight q = if q = 5 then 28 / 23 else if q = 7 then 52 / 45 else
      if q = 17 then 12 / 11 else ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hp : ∀ q ∈ M, q.Prime ∧ 5 ≤ q) (hpow : ∀ q ∈ M, ∃ i : ℕ, q + 1 = 2 ^ i) :
    (∏ q ∈ M, trialWeight q) ≤
      (if 7 ∈ M then 52 / 45 else 1 : ℚ) * (32 / 30) * (128 / 126) * (512 / 508) := by
  let S := M.filter (fun q => q < 511)
  let T := M.filter (fun q => ¬ q < 511)
  have hs : S ⊆ ({7, 31, 127} : Finset ℕ) := by
    intro q hq
    obtain ⟨hM, hlt⟩ := Finset.mem_filter.mp hq
    obtain ⟨i, hi⟩ := hpow q hM
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      small_mersenne_candidates (hp q hM).1 (hp q hM).2 hlt hi
  have hnonneg (q : ℕ) (hq : q ∈ S) : 0 ≤ trialWeight q :=
    zero_le_one.trans (by
      rw [weight]
      exact weight_one_le (by have := (hp q (Finset.mem_filter.mp hq).1).2; omega))
  have hsP : (∏ q ∈ S, trialWeight q) ≤
      (if 7 ∈ M then 52 / 45 else 1 : ℚ) * (32 / 30) * (128 / 126) := by
    by_cases h7 : 7 ∈ M
    · rw [if_pos h7]
      refine (Finset.prod_le_prod_of_subset_of_one_le hs hnonneg ?_).trans ?_
      · intro q hq _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rw [weight]
        exact weight_one_le (by omega)
      · simp_rw [weight]
        decide +kernel
    · rw [if_neg h7]
      have hs' : S ⊆ ({31, 127} : Finset ℕ) := by
        intro q hq
        have hq' := hs hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq' ⊢
        exact hq'.resolve_left fun he => h7 (he ▸ (Finset.mem_filter.mp hq).1)
      refine (Finset.prod_le_prod_of_subset_of_one_le hs' hnonneg ?_).trans ?_
      · intro q hq _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rw [weight]
        exact weight_one_le (by omega)
      · simp_rw [weight]
        decide +kernel
  have hge : ∀ q ∈ T, 511 ≤ q := fun _ hq => Nat.le_of_not_gt (Finset.mem_filter.mp hq).2
  have htP : (∏ q ∈ T, trialWeight q) ≤ (512 / 508 : ℚ) := by
    have hw : (∏ q ∈ T, trialWeight q) = ∏ q ∈ T, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_congr rfl fun q hq => by
        have := hge q hq
        simp only [weight, if_neg (show q ≠ 5 by omega), if_neg (show q ≠ 7 by omega),
          if_neg (show q ≠ 17 by omega)]
    rw [hw]
    convert tail_bound T.card T 511 rfl (by decide) hge (by
      intro q hq q' hq' hl
      obtain ⟨i, hi⟩ := hpow q (Finset.mem_filter.mp hq).1
      obtain ⟨i', hi'⟩ := hpow q' (Finset.mem_filter.mp hq').1
      have hie : i + 1 ≤ i' := by
        by_contra hf
        have hle := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show i' ≤ i by omega)
        omega
      have hle := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hie
      rw [pow_succ] at hle
      omega) using 1; norm_num
  have hprod := Finset.prod_filter_mul_prod_filter_not M (fun q => q < 511) trialWeight
  rw [← hprod]
  exact mul_le_mul hsP htP
    (Finset.prod_nonneg fun q hq => zero_le_one.trans (by
      rw [weight]
      exact weight_one_le (by have := hge q hq; omega)))
    (by split <;> norm_num)

theorem not_all_successors_large {a : ℕ} {P : Finset ℕ} (ha : 64 ≤ a)
    (hp : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (seeds : ({11, 23, 43, 137, 257, 547} : Finset ℕ) ⊆ P)
    (consumed : ∀ q ∈ P, ¬ 257 ∣ q + 1)
    (he : (2 ^ a + 1) * 2188 * (∏ q ∈ P, (q + 1)) =
      2 ^ (a + 1) * 2187 * (∏ q ∈ P, q))
    (h5 : ∀ q ∈ P, 5 ∣ q + 1 → 139 ≤ q)
    (h7 : ∀ q ∈ P, 7 ∣ q + 1 → ¬ 5 ∣ q + 1 → 181 ≤ q) : False := by
  let S : Finset ℕ := {11, 23, 43, 137, 257, 547}
  let Q := P \ S
  let trialWeight (q : ℕ) : ℚ :=
    if q = 5 then 28 / 23 else if q = 7 then 52 / 45 else
      if q = 17 then 12 / 11 else ((q : ℚ) + 1) / ((q : ℚ) - 1)
  have weight_eq (q : ℕ) : trialWeight q = if q = 5 then 28 / 23 else if q = 7 then 52 / 45 else
      if q = 17 then 12 / 11 else ((q : ℚ) + 1) / ((q : ℚ) - 1) := rfl
  have hpQ (q : ℕ) (hq : q ∈ Q) := hp q (Finset.mem_sdiff.mp hq).1
  have e : (2 ^ a + 1) * 8192 * (∏ q ∈ Q, (q + 1)) =
      2 ^ (a + 1) * 6939 * (∏ q ∈ Q, q) := strip_forced_balance seeds he
  have budget := successor_three_budget (Q := Q) (fun q hq => ⟨(hpQ q hq).1, (hpQ q hq).2.2⟩) e
  have hk (p : ℕ) (hpr : p.Prime) (hd : p ∣ 6939) : p ∈ ({3, 257} : Finset ℕ) := by
    rw [show (6939 : ℕ) = 3 ^ 3 * 257 by decide] at hd
    rcases hpr.dvd_mul.mp hd with hd | hd
    · simp [(Nat.prime_dvd_prime_iff_eq hpr Nat.prime_three).mp (hpr.dvd_of_dvd_pow hd)]
    · simp [(Nat.prime_dvd_prime_iff_eq hpr (by norm_num)).mp hd]
  have bh (p : ℕ) (hq : p ∈ Q) :
      1 + 1 / (p : ℚ) ≤ trialWeight p ∧ trialWeight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    by_cases hf : p = 5
    · subst p
      norm_num [trialWeight]
    by_cases hg : p = 7
    · subst p
      norm_num [trialWeight]
    by_cases h : p = 17
    · subst p
      norm_num [trialWeight]
    · rw [weight_eq, if_neg hf, if_neg hg, if_neg h]
      exact ⟨one_add_le_B (hpQ p hq).1.two_le, le_rfl⟩
  have step (p : ℕ) (hp' : p ∈ Q) (c : ℕ) (_ : c ∈ Q) (dvd : c ∣ p + 1)
      (lowest : ∀ c', c'.Prime → c' ≠ 2 → c' ∉ ({3, 257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c')
      (notDefault : trialWeight c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1)) :
      (1 + 1 / (c : ℚ)) * trialWeight p ≤ trialWeight c := by
    by_cases hf : c = 5
    · subst c
      have upper := (bh p hp').2.trans (B_anti (a := 139) (by decide)
        (h5 p (Finset.mem_sdiff.mp hp').1 dvd))
      calc
        (1 + 1 / (5 : ℚ)) * trialWeight p ≤
            (1 + 1 / (5 : ℚ)) * (((139 : ℚ) + 1) / ((139 : ℚ) - 1)) :=
          mul_le_mul_of_nonneg_left upper (by norm_num)
        _ = trialWeight 5 := by norm_num [trialWeight]
    by_cases hg : c = 7
    · subst c
      have no5 : ¬ 5 ∣ p + 1 := fun h => (by decide : ¬ (7 : ℕ) ≤ 5)
        (lowest 5 (by decide) (by decide) (by decide) h)
      have upper := (bh p hp').2.trans (B_anti (a := 181) (by decide)
        (h7 p (Finset.mem_sdiff.mp hp').1 dvd no5))
      calc
        (1 + 1 / (7 : ℚ)) * trialWeight p ≤
            (1 + 1 / (7 : ℚ)) * (((181 : ℚ) + 1) / ((181 : ℚ) - 1)) :=
          mul_le_mul_of_nonneg_left upper (by norm_num)
        _ = trialWeight 7 := by norm_num [trialWeight]
    by_cases h : c = 17
    · subst c
      have hpodd := (hpQ p hp').1.eq_two_or_odd.resolve_left (hpQ p hp').2.1
      obtain ⟨k, hk⟩ := dvd
      have hcases : p = 33 ∨ 67 ≤ p := by omega
      have hp67 : 67 ≤ p := by
        rcases hcases with h | h
        · have hpr := (hpQ p hp').1
          rw [h] at hpr
          norm_num at hpr
        · exact h
      have upper := (bh p hp').2.trans (B_anti (a := 67) (by decide) hp67)
      calc
        (1 + 1 / (17 : ℚ)) * trialWeight p ≤
            (1 + 1 / (17 : ℚ)) * (((67 : ℚ) + 1) / ((67 : ℚ) - 1)) :=
          mul_le_mul_of_nonneg_left upper (by norm_num)
        _ = trialWeight 17 := by norm_num [trialWeight]
    · exact (notDefault (by simp [trialWeight, hf, hg, h])).elim
  obtain ⟨L, hL, hleaf, hmain⟩ := master_gen (fun p hq => ⟨(hpQ p hq).1, (hpQ p hq).2.1⟩)
    hk (by decide) e trialWeight bh step
  have shape (q : ℕ) (hq : q ∈ L) :
      ∃ i : ℕ, 1 ≤ i ∧ q + 1 = 2 ^ i * 3 ^ ((q + 1).factorization 3) := by
    refine leaf_shape (hpQ q (hL hq)).1 (hpQ q (hL hq)).2.1 ?_
    intro c hc hc2 hcd
    have hm := hleaf q hq c hc hc2 hcd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h
    · exact h
    · exact (consumed q (Finset.mem_sdiff.mp (hL hq)).1 (h ▸ hcd)).elim
  have q5 (q : ℕ) (hq : q ∈ L) : 5 ≤ q := by
    have hh := hpQ q (hL hq)
    have hbase := hh.1.two_le
    by_contra hn
    interval_cases q <;> norm_num at hh
  let M := L.filter (fun q => (q + 1).factorization 3 = 0)
  let A := L.filter (fun q => ¬ (q + 1).factorization 3 = 0)
  let B := A.erase 5
  have hm := mersenne_product (M := M) trialWeight weight_eq
    (fun q hq => ⟨(hpQ q (hL (Finset.mem_filter.mp hq).1)).1, q5 q (Finset.mem_filter.mp hq).1⟩)
    (fun q hq => by
      obtain ⟨i, _, heq⟩ := shape q (Finset.mem_filter.mp hq).1
      exact ⟨i, by simpa only [(Finset.mem_filter.mp hq).2, pow_zero, mul_one] using heq⟩)
  have habudget : ∑ q ∈ A, (q + 1).factorization 3 ≤ 3 :=
    (Finset.sum_le_sum_of_subset (show A ⊆ Q from fun q hq => hL (Finset.mem_filter.mp hq).1)).trans budget
  have hB3 : ∑ q ∈ B, (q + 1).factorization 3 ≤ 3 :=
    (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)).trans habudget
  have hBbound (j : ℕ) (hj : ∑ q ∈ B, (q + 1).factorization 3 ≤ j) :
      (∏ q ∈ B, trialWeight q) ≤ (21 / 20 : ℚ) ^ j := by
    calc
      (∏ q ∈ B, trialWeight q) ≤ ∏ q ∈ B, (21 / 20 : ℚ) ^ ((q + 1).factorization 3) := by
        refine Finset.prod_le_prod (fun q hq => zero_le_one.trans (weight_one_le ?_)) ?_
        · have := q5 q (Finset.mem_filter.mp (Finset.mem_erase.mp hq).2).1
          omega
        · intro q hq
          obtain ⟨hnot5, hAq⟩ := Finset.mem_erase.mp hq
          obtain ⟨hLq, hpos⟩ := Finset.mem_filter.mp hAq
          obtain ⟨i, hi, heq⟩ := shape q hLq
          have notS := (Finset.mem_sdiff.mp (hL hLq)).2
          have hnot7 : q ≠ 7 := by
            intro h
            apply hpos
            subst q
            decide +kernel
          rw [weight_eq, if_neg hnot5, if_neg hnot7]
          exact nonMersenne_leaf_weight
            hnot5
            (fun h => notS (h.symm ▸ (by decide : 11 ∈ S)))
            (fun h => notS (h.symm ▸ (by decide : 23 ∈ S)))
            hi (by omega) ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hq).trans hB3) heq
      _ = (21 / 20 : ℚ) ^ (∑ q ∈ B, (q + 1).factorization 3) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ (21 / 20 : ℚ) ^ j := pow_le_pow_right₀ (by norm_num) hj
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => (q + 1).factorization 3 = 0) trialWeight
  have hProd : (∏ q ∈ L, trialWeight q) ≤ (52 / 45 : ℚ) * (32 / 30) * (128 / 126) * (512 / 508) *
      ((21 / 20) ^ 2 * (28 / 23)) := by
    rw [← hsplit]
    have hA0 : 0 ≤ ∏ q ∈ A, trialWeight q := Finset.prod_nonneg fun q hq =>
      zero_le_one.trans (weight_one_le (by have := q5 q (Finset.mem_filter.mp hq).1; omega))
    have hm' : (∏ q ∈ M, trialWeight q) ≤ (52 / 45 : ℚ) * (32 / 30) * (128 / 126) * (512 / 508) :=
      hm.trans (by split <;> norm_num)
    by_cases h5 : 5 ∈ A
    · have hsum := Finset.sum_erase_add A (fun q => (q + 1).factorization 3) h5
      change (∑ q ∈ B, (q + 1).factorization 3) + (6 : ℕ).factorization 3 = _ at hsum
      rw [show (6 : ℕ).factorization 3 = 1 by decide +kernel] at hsum
      have hB2 := hBbound 2 (by omega)
      have hA : (∏ q ∈ A, trialWeight q) ≤ (21 / 20 : ℚ) ^ 2 * (28 / 23) := by
        have he := Finset.prod_erase_mul A trialWeight h5
        rw [← he, show trialWeight 5 = 28 / 23 by norm_num [trialWeight]]
        exact mul_le_mul_of_nonneg_right hB2 (by norm_num)
      exact mul_le_mul hm' hA hA0 (by norm_num)
    · have hAB : B = A := Finset.erase_eq_of_notMem h5
      have hA := hBbound 3 hB3
      rw [hAB] at hA
      exact (mul_le_mul hm' hA hA0 (by norm_num)).trans (by norm_num)
  have haar : (1 : ℚ) / 2 ^ a ≤ 1 / 2 ^ 64 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) ha)
  have contradiction : (2 : ℚ) < 2 := calc
    (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ a) * ((8192 : ℚ) / 6939) * ∏ q ∈ L, trialWeight q := hmain
    _ ≤ (1 + 1 / (2 : ℚ) ^ 64) * ((8192 : ℚ) / 6939) *
        ((52 / 45) * (32 / 30) * (128 / 126) * (512 / 508) * ((21 / 20) ^ 2 * (28 / 23))) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by norm_num)) hProd ?_ (by positivity)
      exact Finset.prod_nonneg fun q hq => zero_le_one.trans (weight_one_le (by have := q5 q hq; omega))
    _ < 2 := by norm_num
  exact (lt_irrefl _ contradiction)

theorem small_successor_source {a : ℕ} {P : Finset ℕ} (ha : 64 ≤ a)
    (hp : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (seeds : ({11, 23, 43, 137, 257, 547} : Finset ℕ) ⊆ P)
    (consumed : ∀ q ∈ P, ¬ 257 ∣ q + 1)
    (he : (2 ^ a + 1) * 2188 * (∏ q ∈ P, (q + 1)) =
      2 ^ (a + 1) * 2187 * (∏ q ∈ P, q)) :
    (∃ q ∈ P, q < 139 ∧ 5 ∣ q + 1) ∨
      (∃ q ∈ P, q < 181 ∧ 7 ∣ q + 1 ∧ ¬ 5 ∣ q + 1) := by
  by_contra h
  exact not_all_successors_large ha hp seeds consumed he
    (fun q hq hd => le_of_not_gt (fun hlt => h (Or.inl ⟨q, hq, hlt, hd⟩)))
    (fun q hq hd hn => le_of_not_gt (fun hlt => h (Or.inr ⟨q, hq, hlt, hd, hn⟩)))

theorem no_shared_successor {a : ℕ} {P : Finset ℕ} (ha : 64 ≤ a)
    (hp : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (seeds : ({11, 23, 43, 137, 257, 547} : Finset ℕ) ⊆ P)
    (consumed : ∀ q ∈ P, ¬ 257 ∣ q + 1)
    (he : (2 ^ a + 1) * 2188 * (∏ q ∈ P, (q + 1)) =
      2 ^ (a + 1) * 2187 * (∏ q ∈ P, q)) :
    ¬ ∃ r ∈ P, 5 ∣ r + 1 ∧ 7 ∣ r + 1 := by
  rintro ⟨r, hr, hr5, hr7⟩
  have h2187 : ∀ q : ℕ, q.Prime → q ∣ 2187 → q ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (z := 3) (e := 7) Nat.prime_three
  have unique := (facts (fun p hq => ⟨(hp p hq).1, (hp p hq).2.1⟩) h2187 he).2.2.1
  have both : 35 ∣ r + 1 :=
    (show Nat.Coprime 5 7 by decide).mul_dvd_of_dvd_of_dvd hr5 hr7
  have hrodd := (hp r hr).1.eq_two_or_odd.resolve_left (hp r hr).2.1
  obtain ⟨k, hk⟩ := both
  have hr139 : 139 ≤ r := by
    by_contra h
    have heq : r = 69 := by omega
    have hpr := (hp r hr).1
    rw [heq] at hpr
    norm_num at hpr
  apply not_all_successors_large ha hp seeds consumed he
  · intro q hq hd
    rwa [unique 5 (by decide) (by decide) (by decide) q hq r hr hd hr5]
  · intro q hq hd hnot
    have heq := unique 7 (by decide) (by decide) (by decide) q hq r hr hd hr7
    exact (hnot (heq ▸ hr5)).elim

private theorem small_five_candidates {q : ℕ} (hp : q.Prime) (hlt : q < 139)
    (hd : 5 ∣ q + 1) : q ∈ ({19, 29, 59, 79, 89, 109} : Finset ℕ) := by
  obtain ⟨k, hk⟩ := hd
  have hm : k ≤ 27 := by omega
  have he : q = 5 * k - 1 := by omega
  subst q
  interval_cases k <;> norm_num at *

private theorem small_seven_candidates {q : ℕ} (hp : q.Prime) (hlt : q < 181)
    (hd : 7 ∣ q + 1) (hnot : ¬ 5 ∣ q + 1) :
    q ∈ ({13, 41, 83, 97, 167} : Finset ℕ) := by
  obtain ⟨k, hk⟩ := hd
  have hm : k ≤ 25 := by omega
  have he : q = 7 * k - 1 := by omega
  subst q
  interval_cases k <;> norm_num at *

theorem remaining_without_thirteen {a : ℕ} {P : Finset ℕ} (ha : 64 ≤ a)
    (hp : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (seeds : ({11, 23, 43, 137, 257, 547} : Finset ℕ) ⊆ P)
    (consumed : ∀ q ∈ P, ¬ 257 ∣ q + 1)
    (he : (2 ^ a + 1) * 2188 * (∏ q ∈ P, (q + 1)) =
      2 ^ (a + 1) * 2187 * (∏ q ∈ P, q))
    (h13 : 13 ∉ P) :
    (∃ q ∈ P, q ∈ ({19, 29, 59, 79, 89, 109} : Finset ℕ)) ∨
      (∃ q ∈ P, q ∈ ({41, 83, 167} : Finset ℕ)) := by
  rcases small_successor_source ha hp seeds consumed he with h | h
  · obtain ⟨q, hq, hlt, hd⟩ := h
    exact Or.inl ⟨q, hq, small_five_candidates (hp q hq).1 hlt hd⟩
  · obtain ⟨q, hq, hlt, hd, hnot⟩ := h
    have h2187 : ∀ q : ℕ, q.Prime → q ∣ 2187 → q ∈ ({3} : Finset ℕ) :=
      prime_dvd_prime_pow (z := 3) (e := 7) Nat.prime_three
    obtain ⟨_, _, _, _, _, squarefree, _, _⟩ :=
      facts (fun p h => ⟨(hp p h).1, (hp p h).2.1⟩) h2187 he
    have hq97 : q ≠ 97 := by
      intro heq
      subst q
      exact squarefree 7 (by decide) (by decide) (by decide) 97 hq (by decide)
    have hq13 : q ≠ 13 := fun h => h13 (h ▸ hq)
    have hm := small_seven_candidates (hp q hq).1 hlt hd hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, hq97, hq13, false_or] at hm
    exact Or.inr ⟨q, hq, by simpa only [Finset.mem_insert, Finset.mem_singleton] using hm⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1.H3 := by
  intro smallFive smallSeven a P ha r h48 h112 hp seeds consumed balance h5 h7 h13
  have hcons (q : ℕ) (hq : q ∈ P) := (consumed q hq).1
  have separated (q : ℕ) (hq : q ∈ P) (hq5 : 5 ∣ q + 1) (hq7 : 7 ∣ q + 1) : False :=
    no_shared_successor ha hp seeds hcons balance ⟨q, hq, hq5, hq7⟩
  by_cases first : ∃ q ∈ P, q ∈ ({19, 29, 59, 79, 89, 109} : Finset ℕ)
  · exact smallFive a P ha r h48 h112 hp seeds consumed balance h5 h7 h13 separated first
  · rcases remaining_without_thirteen ha hp seeds hcons balance h13 with h | h
    · exact (first h).elim
    · exact smallSeven a P ha r h48 h112 hp seeds consumed balance h5 h7 h13 separated
        (fun q hq hmem => first ⟨q, hq, hmem⟩) h

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1_H3_R1
