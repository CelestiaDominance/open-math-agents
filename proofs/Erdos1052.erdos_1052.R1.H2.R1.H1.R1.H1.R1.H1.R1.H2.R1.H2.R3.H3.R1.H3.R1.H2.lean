import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1_H3_R1

/-! The small source of 7 already uses one of the three available factors of 3.
Counting it against that budget closes this case.

Credit: CelestiaDominance.
-/

namespace Erdos1052SmallSevenSource

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (B_anti facts master_gen mersenne_bound one_add_le_B prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1_H3_R1
  (strip_forced_balance successor_three_budget leaf_shape nonMersenne_leaf_weight)

theorem contradiction_with_small_seven_source {a : ℕ} {P : Finset ℕ} (ha : 64 ≤ a)
    (hp : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (seeds : ({11, 23, 43, 137, 257, 547} : Finset ℕ) ⊆ P)
    (consumed : ∀ q ∈ P, ¬ 257 ∣ q + 1)
    (he : (2 ^ a + 1) * 2188 * (∏ q ∈ P, (q + 1)) =
      2 ^ (a + 1) * 2187 * (∏ q ∈ P, q))
    (h5 : ∀ q ∈ P, 5 ∣ q + 1 → 139 ≤ q)
    {r : ℕ} (hr : r ∈ P) (hrlist : r ∈ ({41, 83, 167} : Finset ℕ)) : False := by
  have r41 : 41 ≤ r := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hrlist
    omega
  have h2187 : ∀ q : ℕ, q.Prime → q ∣ 2187 → q ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (z := 3) (e := 7) Nat.prime_three
  have unique := (facts (fun p hq => ⟨(hp p hq).1, (hp p hq).2.1⟩) h2187 he).2.2.1
  have hr7 : 7 ∣ r + 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hrlist
    rcases hrlist with rfl | rfl | rfl <;> decide
  have hr3 : 1 ≤ (r + 1).factorization 3 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hrlist
    rcases hrlist with rfl | rfl | rfl <;> decide +kernel
  have h7 (q : ℕ) (hq : q ∈ P) (hd : 7 ∣ q + 1) : 41 ≤ q := by
    rwa [unique 7 (by decide) (by decide) (by decide) q hq r hr hd hr7]
  let S : Finset ℕ := {11, 23, 43, 137, 257, 547}
  let Q := P \ S
  have hrQ : r ∈ Q := by
    refine Finset.mem_sdiff.mpr ⟨hr, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hrlist
    rcases hrlist with rfl | rfl | rfl <;> decide
  let trialWeight (q : ℕ) : ℚ :=
    if q = 5 then 28 / 23 else if q = 7 then 6 / 5 else
      if q = 17 then 12 / 11 else ((q : ℚ) + 1) / ((q : ℚ) - 1)
  have weight_eq (q : ℕ) : trialWeight q = if q = 5 then 28 / 23 else if q = 7 then 6 / 5 else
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
      (_ : ∀ c', c'.Prime → c' ≠ 2 → c' ∉ ({3, 257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c')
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
      have upper := (bh p hp').2.trans (B_anti (a := 41) (by decide)
        (h7 p (Finset.mem_sdiff.mp hp').1 dvd))
      calc
        (1 + 1 / (7 : ℚ)) * trialWeight p ≤
            (1 + 1 / (7 : ℚ)) * (((41 : ℚ) + 1) / ((41 : ℚ) - 1)) :=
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
  let M := L.filter (fun q => (q + 1).factorization 3 = 0)
  let A := L.filter (fun q => ¬ (q + 1).factorization 3 = 0)
  let B := A.erase 5
  let μ (q : ℕ) : ℚ := if q = 3 then 1 else trialWeight q
  have hmShape (q : ℕ) (hq : q ∈ M) : ∃ i : ℕ, q + 1 = 2 ^ i := by
    obtain ⟨i, _, heq⟩ := shape q (Finset.mem_filter.mp hq).1
    exact ⟨i, by simpa only [(Finset.mem_filter.mp hq).2, pow_zero, mul_one] using heq⟩
  have hqnot3 (q : ℕ) (hq : q ∈ L) : q ≠ 3 := (hpQ q (hL hq)).2.2
  have hμ : (∏ q ∈ M, trialWeight q) = ∏ q ∈ M, μ q :=
    Finset.prod_congr rfl fun q hq => by simp [μ, hqnot3 q (Finset.mem_filter.mp hq).1]
  have hweightPos (q : ℕ) (hq : q ∈ L) : 0 < trialWeight q := by
    have lower := (bh q (hL hq)).1
    have h : 0 ≤ 1 / (q : ℚ) := by positivity
    linarith
  have hm : (∏ q ∈ M, trialWeight q) ≤
      (6 / 5 : ℚ) * (32 / 30) * (128 / 126) * (2048 / 2047) := by
    rw [hμ]
    have h := mersenne_bound μ M
      (fun q hq => (hpQ q (hL (Finset.mem_filter.mp hq).1)).1) hmShape
      (fun q hq => by
        have hqL := (Finset.mem_filter.mp hq).1
        simpa only [μ, if_neg (hqnot3 q hqL)] using
          And.intro (hweightPos q hqL) (bh q (hL hqL)).2)
      (by norm_num [μ, trialWeight])
    rw [show μ 3 = 1 by norm_num [μ],
      show μ 7 = 6 / 5 by norm_num [μ, trialWeight],
      show μ 31 = 32 / 30 by norm_num [μ, trialWeight],
      show μ 127 = 128 / 126 by norm_num [μ, trialWeight], one_mul] at h
    exact h
  have rNotLeaf : r ∉ L := fun hrL => (by decide : 7 ∉ ({3, 257} : Finset ℕ))
    (hleaf r hrL 7 (by decide) (by decide) hr7)
  have erasedSum := Finset.sum_erase_add Q (fun q => (q + 1).factorization 3) hrQ
  have habudget : ∑ q ∈ A, (q + 1).factorization 3 ≤ 2 := by
    have sub : A ⊆ Q.erase r := by
      intro q hq
      have hqL := (Finset.mem_filter.mp hq).1
      exact Finset.mem_erase.mpr ⟨fun h => rNotLeaf (h ▸ hqL), hL hqL⟩
    have hs := Finset.sum_le_sum_of_subset (f := fun q => (q + 1).factorization 3) sub
    omega
  have hB2 : ∑ q ∈ B, (q + 1).factorization 3 ≤ 2 :=
    (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)).trans habudget
  have hBbound (j : ℕ) (hj : ∑ q ∈ B, (q + 1).factorization 3 ≤ j) :
      (∏ q ∈ B, trialWeight q) ≤ (21 / 20 : ℚ) ^ j := by
    calc
      (∏ q ∈ B, trialWeight q) ≤ ∏ q ∈ B, (21 / 20 : ℚ) ^ ((q + 1).factorization 3) := by
        refine Finset.prod_le_prod (fun q hq => (hweightPos q (Finset.mem_filter.mp (Finset.mem_erase.mp hq).2).1).le) ?_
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
            hi (by omega) ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hq).trans (hB2.trans (by decide))) heq
      _ = (21 / 20 : ℚ) ^ (∑ q ∈ B, (q + 1).factorization 3) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ (21 / 20 : ℚ) ^ j := pow_le_pow_right₀ (by norm_num) hj
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => (q + 1).factorization 3 = 0) trialWeight
  have hProd : (∏ q ∈ L, trialWeight q) ≤ (6 / 5 : ℚ) * (32 / 30) * (128 / 126) * (2048 / 2047) *
      ((21 / 20) * (28 / 23)) := by
    rw [← hsplit]
    have hA0 : 0 ≤ ∏ q ∈ A, trialWeight q := Finset.prod_nonneg fun q hq =>
      (hweightPos q (Finset.mem_filter.mp hq).1).le
    by_cases h5 : 5 ∈ A
    · have hsum := Finset.sum_erase_add A (fun q => (q + 1).factorization 3) h5
      change (∑ q ∈ B, (q + 1).factorization 3) + (6 : ℕ).factorization 3 = _ at hsum
      rw [show (6 : ℕ).factorization 3 = 1 by decide +kernel] at hsum
      have hB1 := hBbound 1 (by omega)
      have hA : (∏ q ∈ A, trialWeight q) ≤ (21 / 20 : ℚ) * (28 / 23) := by
        have he := Finset.prod_erase_mul A trialWeight h5
        rw [← he, show trialWeight 5 = 28 / 23 by norm_num [trialWeight]]
        exact mul_le_mul_of_nonneg_right (by simpa only [pow_one] using hB1) (by norm_num)
      exact mul_le_mul hm hA hA0 (by norm_num)
    · have hAB : B = A := Finset.erase_eq_of_notMem h5
      have hA := hBbound 2 hB2
      rw [hAB] at hA
      exact (mul_le_mul hm hA hA0 (by norm_num)).trans (by norm_num)
  have haar : (1 : ℚ) / 2 ^ a ≤ 1 / 2 ^ 64 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) ha)
  have contradiction : (2 : ℚ) < 2 := calc
    (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ a) * ((8192 : ℚ) / 6939) * ∏ q ∈ L, trialWeight q := hmain
    _ ≤ (1 + 1 / (2 : ℚ) ^ 64) * ((8192 : ℚ) / 6939) *
        ((6 / 5) * (32 / 30) * (128 / 126) * (2048 / 2047) * ((21 / 20) * (28 / 23))) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by norm_num)) hProd ?_ (by positivity)
      exact Finset.prod_nonneg fun q hq => (hweightPos q hq).le
    _ < 2 := by norm_num
  exact (lt_irrefl _ contradiction)

private theorem small_five_candidates {q : ℕ} (hp : q.Prime) (hlt : q < 139)
    (hd : 5 ∣ q + 1) : q ∈ ({19, 29, 59, 79, 89, 109} : Finset ℕ) := by
  obtain ⟨k, hk⟩ := hd
  have hm : k ≤ 27 := by omega
  have he : q = 5 * k - 1 := by omega
  subst q
  interval_cases k <;> norm_num at *

end Erdos1052SmallSevenSource

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1_H3_R1.H2 := by
  intro a P ha _ _ _ hp seeds consumed balance _ _ _ _ noSmallFive someSmallSeven
  obtain ⟨r, hr, hrlist⟩ := someSmallSeven
  apply Erdos1052SmallSevenSource.contradiction_with_small_seven_source ha hp seeds
    (fun q hq => (consumed q hq).1) balance ?_ hr hrlist
  intro q hq hd
  by_contra hlt
  exact noSmallFive q hq
    (Erdos1052SmallSevenSource.small_five_candidates (hp q hq).1 (by omega) hd)
