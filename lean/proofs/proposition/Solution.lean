import Mathlib
import Target

open scoped BigOperators

private lemma NSSP6172.arc_symm {n : ℕ} {loop i j : Fin n}
    (h : singleLoopDoublePath_arc loop i j) : singleLoopDoublePath_arc loop j i := by
  rcases h with h1 | h2 | ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl h1)
  · exact Or.inl h2
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)

private lemma NSSP6172.realizes_eq_zero {n : ℕ} {loop : Fin n} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : singleLoopDoublePath_Realizes loop A) {i j : Fin n}
    (h : ¬ singleLoopDoublePath_arc loop i j) : A i j = 0 := by
  by_contra hne
  exact h ((hA i j).mp hne)

private lemma NSSP6172.realizes_ne_zero {n : ℕ} {loop : Fin n} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : singleLoopDoublePath_Realizes loop A) {i j : Fin n}
    (h : singleLoopDoublePath_arc loop i j) : A i j ≠ 0 :=
  (hA i j).mpr h

private lemma NSSP6172.zero_on_arc_of_hadamard {n : ℕ} {loop : Fin n}
    {A X : Matrix (Fin n) (Fin n) ℝ}
    (hA : singleLoopDoublePath_Realizes loop A)
    (hAX : ∀ i j, A i j * X i j = 0) :
    ∀ i j, singleLoopDoublePath_arc loop i j → X.transpose i j = 0 := by
  intro i j harc
  have h1 := hAX j i
  have hne := NSSP6172.realizes_ne_zero hA (NSSP6172.arc_symm harc)
  exact (mul_eq_zero.mp h1).resolve_left hne

private lemma NSSP6172.mul_apply_eq {n : ℕ} {loop : Fin n} {A Y : Matrix (Fin n) (Fin n) ℝ}
    (hA : singleLoopDoublePath_Realizes loop A) (i j : Fin n) :
    (A * Y) i j =
      (if h : 0 < i.val then A i ⟨i.val - 1, by omega⟩ * Y ⟨i.val - 1, by omega⟩ j else 0) +
      (if i = loop then A i i * Y i j else 0) +
      (if h : i.val + 1 < n then A i ⟨i.val + 1, h⟩ * Y ⟨i.val + 1, h⟩ j else 0) := by
  rw [Matrix.mul_apply]
  have hsum : ∀ k : Fin n, A i k * Y k j =
      (if 0 < i.val ∧ k.val + 1 = i.val then A i k * Y k j else 0) +
      (if i = loop ∧ k = i then A i k * Y k j else 0) +
      (if i.val + 1 < n ∧ k.val = i.val + 1 then A i k * Y k j else 0) := by
    intro k
    by_cases h1 : k.val + 1 = i.val
    · have h0 : 0 < i.val := by omega
      have h2 : ¬ (i = loop ∧ k = i) := by intro ⟨_, hk⟩; subst hk; omega
      have h3 : ¬ (i.val + 1 < n ∧ k.val = i.val + 1) := by omega
      simp [h0, h1, h2, h3]
    · by_cases h2 : i = loop ∧ k = i
      · have h1' : ¬ (0 < i.val ∧ k.val + 1 = i.val) := by omega
        have h3 : ¬ (i.val + 1 < n ∧ k.val = i.val + 1) := by rcases h2 with ⟨_, rfl⟩; omega
        rw [if_neg h1', if_pos h2, if_neg h3]; ring
      · by_cases h3 : k.val = i.val + 1
        · have hlt : i.val + 1 < n := by omega
          have h1' : ¬ (0 < i.val ∧ k.val + 1 = i.val) := by omega
          rw [if_neg h1', if_neg h2, if_pos ⟨hlt, h3⟩]; ring
        · have harc : ¬ singleLoopDoublePath_arc loop i k := by
            intro h
            rcases h with ha | hb | ⟨hc, hd⟩
            · exact h3 ha.symm
            · exact h1 hb
            · exact h2 ⟨hc, hd.trans hc.symm⟩
          have h0 : A i k = 0 := NSSP6172.realizes_eq_zero hA harc
          have h1' : ¬ (0 < i.val ∧ k.val + 1 = i.val) := by omega
          have h3' : ¬ (i.val + 1 < n ∧ k.val = i.val + 1) := by omega
          rw [h0, if_neg h1', if_neg h2, if_neg h3']; ring
  rw [Finset.sum_congr rfl (fun k _ => hsum k), Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · by_cases h0 : 0 < i.val
      · simp only [h0, true_and, dite_true]
        rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
        · rw [if_pos (Nat.sub_add_cancel h0)]
        · intro k _ hne
          have : k.val + 1 ≠ i.val := by intro hk; apply hne; ext; simp; omega
          simp [this]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      · simp [h0]
    · by_cases hi : i = loop
      · simp only [hi, true_and, ite_true]
        rw [Finset.sum_eq_single loop]
        · simp
        · intro k _ hne; simp [hne]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      · simp [hi]
  · by_cases hlt : i.val + 1 < n
    · simp only [hlt, true_and, dite_true]
      rw [Finset.sum_eq_single ⟨i.val + 1, hlt⟩]
      · simp
      · intro k _ hne
        have : k.val ≠ i.val + 1 := by intro hk; apply hne; ext; exact hk
        simp [this]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · simp [hlt]

private lemma NSSP6172.mul_right_apply_eq {n : ℕ} {loop : Fin n} {A Y : Matrix (Fin n) (Fin n) ℝ}
    (hA : singleLoopDoublePath_Realizes loop A) (i j : Fin n) :
    (Y * A) i j =
      (if h : 0 < j.val then Y i ⟨j.val - 1, by omega⟩ * A ⟨j.val - 1, by omega⟩ j else 0) +
      (if j = loop then Y i j * A j j else 0) +
      (if h : j.val + 1 < n then Y i ⟨j.val + 1, h⟩ * A ⟨j.val + 1, h⟩ j else 0) := by
  have hAt : singleLoopDoublePath_Realizes loop A.transpose := by
    intro r c
    rw [Matrix.transpose_apply, hA c r]
    exact ⟨NSSP6172.arc_symm, NSSP6172.arc_symm⟩
  have h := NSSP6172.mul_apply_eq hAt (Y := Y.transpose) j i
  have htr : (A.transpose * Y.transpose) j i = (Y * A) i j := by
    rw [← Matrix.transpose_mul, Matrix.transpose_apply]
  rw [htr] at h
  simpa [Matrix.transpose_apply, mul_comm] using h

private lemma NSSP6172.comm_entry {n : ℕ} {A Y : Matrix (Fin n) (Fin n) ℝ}
    (hcomm : A * Y - Y * A = 0) (i j : Fin n) : (A * Y) i j = (Y * A) i j := by
  have h := congr_fun (congr_fun hcomm i) j
  simp [Matrix.sub_apply] at h
  linarith

-- Reversal symmetry
private lemma NSSP6172.arc_rev {n : ℕ} {loop i j : Fin n} :
    singleLoopDoublePath_arc loop.rev i.rev j.rev ↔ singleLoopDoublePath_arc loop i j := by
  simp only [singleLoopDoublePath_arc, Fin.val_rev, Fin.rev_inj]
  constructor <;> intro h <;> rcases h with h1 | h2 | ⟨h3, h4⟩
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inr ⟨h3, h4⟩)
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inr ⟨h3, h4⟩)

private def NSSP6172.revMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => M i.rev j.rev

private lemma NSSP6172.revMat_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    NSSP6172.revMat (A * B) = NSSP6172.revMat A * NSSP6172.revMat B := by
  ext i j
  simp only [NSSP6172.revMat, Matrix.of_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp Fin.revPerm (fun k => A i.rev k * B k j.rev)).symm

private lemma NSSP6172.revMat_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (NSSP6172.revMat M).transpose = NSSP6172.revMat M.transpose := by
  ext i j; rfl

private lemma NSSP6172.revMat_revMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    NSSP6172.revMat (NSSP6172.revMat M) = M := by
  ext i j; simp [NSSP6172.revMat, Fin.rev_rev]

private lemma NSSP6172.revMat_realizes {n : ℕ} {loop : Fin n} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : singleLoopDoublePath_Realizes loop A) :
    singleLoopDoublePath_Realizes loop.rev (NSSP6172.revMat A) := by
  intro i j
  simp only [NSSP6172.revMat, Matrix.of_apply, hA i.rev j.rev]
  have h1 : singleLoopDoublePath_arc loop i.rev j.rev ↔
      singleLoopDoublePath_arc loop.rev i.rev.rev j.rev.rev :=
    NSSP6172.arc_rev.symm
  simpa [Fin.rev_rev] using h1

private lemma NSSP6172.revMat_hasNSSP {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h : singleLoopDoublePath_HasNSSP A) :
    singleLoopDoublePath_HasNSSP (NSSP6172.revMat A) := by
  intro X hAX hcomm
  have hAX' : ∀ i j, A i j * (NSSP6172.revMat X) i j = 0 := by
    intro i j
    have h1 := hAX i.rev j.rev
    simpa [NSSP6172.revMat, Fin.rev_rev] using h1
  have hcomm' : A * (NSSP6172.revMat X).transpose - (NSSP6172.revMat X).transpose * A = 0 := by
    have h1 : NSSP6172.revMat (NSSP6172.revMat A * X.transpose - X.transpose * NSSP6172.revMat A) = 0 := by
      rw [hcomm]; ext i j; simp [NSSP6172.revMat]
    have hsub : ∀ U V : Matrix (Fin n) (Fin n) ℝ,
        NSSP6172.revMat (U - V) = NSSP6172.revMat U - NSSP6172.revMat V := by
      intro U V; ext i j; rfl
    rw [hsub, NSSP6172.revMat_mul, NSSP6172.revMat_mul, NSSP6172.revMat_revMat,
      ← NSSP6172.revMat_transpose] at h1
    exact h1
  have hX0 := h (NSSP6172.revMat X) hAX' hcomm'
  ext i j
  have h2 := congr_fun (congr_fun hX0 i.rev) j.rev
  simpa [NSSP6172.revMat, Fin.rev_rev] using h2

private lemma NSSP6172.allows_rev {n : ℕ} (loop : Fin n) :
    singleLoopDoublePath_Allows loop.rev ↔ singleLoopDoublePath_Allows loop := by
  constructor
  · rintro ⟨A, hA, hN⟩
    refine ⟨NSSP6172.revMat A, ?_, NSSP6172.revMat_hasNSSP hN⟩
    simpa [Fin.rev_rev] using NSSP6172.revMat_realizes hA
  · rintro ⟨A, hA, hN⟩
    exact ⟨NSSP6172.revMat A, NSSP6172.revMat_realizes hA, NSSP6172.revMat_hasNSSP hN⟩

private lemma NSSP6172.requires_rev {n : ℕ} (loop : Fin n) :
    singleLoopDoublePath_Requires loop.rev ↔ singleLoopDoublePath_Requires loop := by
  constructor
  · intro h A hA
    have h2 := NSSP6172.revMat_hasNSSP (h (NSSP6172.revMat A) (NSSP6172.revMat_realizes hA))
    rwa [NSSP6172.revMat_revMat] at h2
  · intro h A hA
    have hA' : singleLoopDoublePath_Realizes loop (NSSP6172.revMat A) := by
      simpa [Fin.rev_rev] using NSSP6172.revMat_realizes hA
    have h2 := NSSP6172.revMat_hasNSSP (h (NSSP6172.revMat A) hA')
    rwa [NSSP6172.revMat_revMat] at h2

-- Part 1: Odd n and Even (loop.val + 1) implies not Allows
private noncomputable def NSSP6172.vRec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 =>
    if h : 2 * m + 2 < n then
      -(A ⟨2 * m + 1, by omega⟩ ⟨2 * m, by omega⟩ /
        A ⟨2 * m + 1, by omega⟩ ⟨2 * m + 2, h⟩) * NSSP6172.vRec A m
    else 0

private noncomputable def NSSP6172.wRec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 =>
    if h : 2 * m + 2 < n then
      -(A ⟨2 * m, by omega⟩ ⟨2 * m + 1, by omega⟩ /
        A ⟨2 * m + 2, h⟩ ⟨2 * m + 1, by omega⟩) * NSSP6172.wRec A m
    else 0

private lemma NSSP6172.not_allows_of_odd_even {n : ℕ} (hn : 0 < n) (loop : Fin n)
    (hodd : Odd n) (heven : Even (loop.val + 1)) :
    ¬ singleLoopDoublePath_Allows loop := by
  rintro ⟨A, hA, hNSSP⟩
  have hloop_odd : loop.val % 2 = 1 := by rcases heven with ⟨t, ht⟩; omega
  let v : Fin n → ℝ := fun i => if i.val % 2 = 0 then NSSP6172.vRec A (i.val / 2) else 0
  let w : Fin n → ℝ := fun i => if i.val % 2 = 0 then NSSP6172.wRec A (i.val / 2) else 0
  have hAv : ∀ i : Fin n, ∑ j : Fin n, A i j * v j = 0 := by
    intro i
    by_cases hi : i.val % 2 = 0
    · apply Finset.sum_eq_zero
      intro j _
      by_cases hj : j.val % 2 = 0
      · have harc : ¬ singleLoopDoublePath_arc loop i j := by
          intro h; rcases h with h1 | h2 | ⟨rfl, rfl⟩ <;> omega
        rw [NSSP6172.realizes_eq_zero hA harc, zero_mul]
      · simp [v, hj]
    · have hlt : i.val + 1 < n := by rcases hodd with ⟨t, ht⟩; omega
      let m := i.val / 2
      have hm1 : i.val = 2 * m + 1 := by omega
      let jL : Fin n := ⟨2 * m, by omega⟩
      let jR : Fin n := ⟨2 * m + 2, by omega⟩
      have hsum : ∑ j : Fin n, A i j * v j = A i jL * v jL + A i jR * v jR := by
        rw [← Finset.sum_subset (s₁ := {jL, jR}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair (by intro h; have := congr_arg Fin.val h; dsimp [jL, jR] at this; omega)]
        · intro j _ hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          by_cases hj : j.val % 2 = 0
          · have harc : ¬ singleLoopDoublePath_arc loop i j := by
              intro h; rcases h with h1 | h2 | ⟨_, rfl⟩
              · apply hnot.2; ext; dsimp [jR]; omega
              · apply hnot.1; ext; dsimp [jL]; omega
              · omega
            rw [NSSP6172.realizes_eq_zero hA harc, zero_mul]
          · simp [v, hj]
      rw [hsum]
      have hne : A i jR ≠ 0 := NSSP6172.realizes_ne_zero hA (Or.inl (by dsimp [jR]; omega))
      have hvL : v jL = NSSP6172.vRec A m := by simp [v, jL]
      have hvR : v jR = -(A i jL / A i jR) * NSSP6172.vRec A m := by
        have hmod : jR.val % 2 = 0 := by dsimp [jR]; omega
        have hdiv : jR.val / 2 = m + 1 := by dsimp [jR]; omega
        have hlt' : 2 * m + 2 < n := by omega
        have hi_eq : (⟨2 * m + 1, by omega⟩ : Fin n) = i := by ext; simp [hm1]
        have hjL_eq : (⟨2 * m, by omega⟩ : Fin n) = jL := by ext; rfl
        have hjR_eq : (⟨2 * m + 2, hlt'⟩ : Fin n) = jR := by ext; rfl
        dsimp only [v]
        rw [if_pos hmod, hdiv, NSSP6172.vRec, dif_pos hlt', hi_eq, hjL_eq, hjR_eq]
      rw [hvL, hvR]
      field_simp [hne]
      ring
  have hwA : ∀ j : Fin n, ∑ i : Fin n, w i * A i j = 0 := by
    intro j
    by_cases hj : j.val % 2 = 0
    · apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i.val % 2 = 0
      · have harc : ¬ singleLoopDoublePath_arc loop i j := by
          intro h; rcases h with h1 | h2 | ⟨rfl, rfl⟩ <;> omega
        rw [NSSP6172.realizes_eq_zero hA harc, mul_zero]
      · simp [w, hi]
    · have hlt : j.val + 1 < n := by rcases hodd with ⟨t, ht⟩; omega
      let m := j.val / 2
      have hm1 : j.val = 2 * m + 1 := by omega
      let iL : Fin n := ⟨2 * m, by omega⟩
      let iR : Fin n := ⟨2 * m + 2, by omega⟩
      have hsum : ∑ i : Fin n, w i * A i j = w iL * A iL j + w iR * A iR j := by
        rw [← Finset.sum_subset (s₁ := {iL, iR}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair (by intro h; have := congr_arg Fin.val h; dsimp [iL, iR] at this; omega)]
        · intro i _ hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          by_cases hi : i.val % 2 = 0
          · have harc : ¬ singleLoopDoublePath_arc loop i j := by
              intro h; rcases h with h1 | h2 | ⟨rfl, _⟩
              · apply hnot.1; ext; dsimp [iL]; omega
              · apply hnot.2; ext; dsimp [iR]; omega
              · omega
            rw [NSSP6172.realizes_eq_zero hA harc, mul_zero]
          · simp [w, hi]
      rw [hsum]
      have hne : A iR j ≠ 0 := NSSP6172.realizes_ne_zero hA (Or.inr (Or.inl (by dsimp [iR]; omega)))
      have hwL : w iL = NSSP6172.wRec A m := by simp [w, iL]
      have hwR : w iR = -(A iL j / A iR j) * NSSP6172.wRec A m := by
        have hmod : iR.val % 2 = 0 := by dsimp [iR]; omega
        have hdiv : iR.val / 2 = m + 1 := by dsimp [iR]; omega
        have hlt' : 2 * m + 2 < n := by omega
        have hj_eq : (⟨2 * m + 1, by omega⟩ : Fin n) = j := by ext; simp [hm1]
        have hiL_eq : (⟨2 * m, by omega⟩ : Fin n) = iL := by ext; rfl
        have hiR_eq : (⟨2 * m + 2, hlt'⟩ : Fin n) = iR := by ext; rfl
        dsimp only [w]
        rw [if_pos hmod, hdiv, NSSP6172.wRec, dif_pos hlt', hj_eq, hiL_eq, hiR_eq]
      rw [hwL, hwR]
      field_simp [hne]
      ring
  let X : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => w i * v j
  have hAX : ∀ i j, A i j * X i j = 0 := by
    intro i j
    by_cases harc : singleLoopDoublePath_arc loop i j
    · rcases harc with h1 | h2 | ⟨rfl, rfl⟩
      · by_cases hi : i.val % 2 = 0
        · have hj : j.val % 2 ≠ 0 := by omega
          simp [X, v, hj]
        · simp [X, w, hi]
      · by_cases hi : i.val % 2 = 0
        · have hj : j.val % 2 ≠ 0 := by omega
          simp [X, v, hj]
        · simp [X, w, hi]
      · simp [X, w, hloop_odd]
    · rw [NSSP6172.realizes_eq_zero hA harc, zero_mul]
  have hcomm : A * X.transpose - X.transpose * A = 0 := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.zero_apply, Matrix.mul_apply, Matrix.transpose_apply,
      X, Matrix.of_apply]
    have h1 : ∑ k : Fin n, A i k * (w j * v k) = (∑ k : Fin n, A i k * v k) * w j := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro k _; ring
    have h2 : ∑ k : Fin n, w k * v i * A k j = v i * (∑ k : Fin n, w k * A k j) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
    rw [h1, h2, hAv i, hwA j]; ring
  have hX0 := hNSSP X hAX hcomm
  have h00 := congr_fun (congr_fun hX0 ⟨0, hn⟩) ⟨0, hn⟩
  simp [X, v, w, NSSP6172.vRec, NSSP6172.wRec] at h00

-- Universal odd-parity vanishing for i, j >= loop
private lemma NSSP6172.odd_zero_ge_upper {n : ℕ} {loop : Fin n}
    {A Y : Matrix (Fin n) (Fin n) ℝ}
    (hA : singleLoopDoublePath_Realizes loop A)
    (hYarc : ∀ i j, singleLoopDoublePath_arc loop i j → Y i j = 0)
    (hcomm : A * Y - Y * A = 0) :
    ∀ m : ℕ, ∀ i j : Fin n, loop.val ≤ i.val → j.val = i.val + (2 * m + 1) → Y i j = 0 := by
  intro m
  induction m with
  | zero =>
    intro i j _ hij
    exact hYarc i j (Or.inl (by omega))
  | succ m ih =>
    suffices haux : ∀ d : ℕ, ∀ i j : Fin n,
        loop.val ≤ i.val → j.val = i.val + (2 * (m + 1) + 1) → n - 1 - j.val = d → Y i j = 0 by
      intro i j hli hij
      exact haux (n - 1 - j.val) i j hli hij rfl
    intro d
    induction d with
    | zero =>
      intro i j hli hij hd
      have hj_top : ¬ (j.val + 1 < n) := by omega
      let i1 : Fin n := ⟨i.val + 1, by omega⟩
      have hce := NSSP6172.comm_entry hcomm i1 j
      rw [NSSP6172.mul_apply_eq hA, NSSP6172.mul_right_apply_eq hA] at hce
      have hi1_pos : 0 < i1.val := by dsimp [i1]; omega
      have hi1_ne : i1 ≠ loop := by intro h; have := congr_arg Fin.val h; dsimp [i1] at this; omega
      have hi1_lt : i1.val + 1 < n := by dsimp [i1]; omega
      have hj_pos : 0 < j.val := by omega
      have hj_ne : j ≠ loop := by intro h; have := congr_arg Fin.val h; omega
      have h_i1_pred : (⟨i1.val - 1, by omega⟩ : Fin n) = i := by ext; simp [i1]
      have hY1 : Y ⟨i1.val + 1, hi1_lt⟩ j = 0 :=
        ih ⟨i1.val + 1, hi1_lt⟩ j (by dsimp [i1]; omega) (by dsimp [i1]; omega)
      have hY2 : Y i1 ⟨j.val - 1, by omega⟩ = 0 :=
        ih i1 ⟨j.val - 1, by omega⟩ (by dsimp [i1]; omega) (by dsimp [i1]; omega)
      rw [dif_pos hi1_pos, if_neg hi1_ne, dif_pos hi1_lt, dif_pos hj_pos, if_neg hj_ne,
        dif_neg hj_top, h_i1_pred, hY1, hY2] at hce
      have hmul0 : A i1 i * Y i j = 0 := by linarith
      have hne : A i1 i ≠ 0 := NSSP6172.realizes_ne_zero hA (Or.inr (Or.inl rfl))
      exact (mul_eq_zero.mp hmul0).resolve_left hne
    | succ d ihd =>
      intro i j hli hij hd
      have hj_lt : j.val + 1 < n := by omega
      let i1 : Fin n := ⟨i.val + 1, by omega⟩
      have hce := NSSP6172.comm_entry hcomm i1 j
      rw [NSSP6172.mul_apply_eq hA, NSSP6172.mul_right_apply_eq hA] at hce
      have hi1_pos : 0 < i1.val := by dsimp [i1]; omega
      have hi1_ne : i1 ≠ loop := by intro h; have := congr_arg Fin.val h; dsimp [i1] at this; omega
      have hi1_lt : i1.val + 1 < n := by dsimp [i1]; omega
      have hj_pos : 0 < j.val := by omega
      have hj_ne : j ≠ loop := by intro h; have := congr_arg Fin.val h; omega
      have h_i1_pred : (⟨i1.val - 1, by omega⟩ : Fin n) = i := by ext; simp [i1]
      have hY1 : Y ⟨i1.val + 1, hi1_lt⟩ j = 0 :=
        ih ⟨i1.val + 1, hi1_lt⟩ j (by dsimp [i1]; omega) (by dsimp [i1]; omega)
      have hY2 : Y i1 ⟨j.val - 1, by omega⟩ = 0 :=
        ih i1 ⟨j.val - 1, by omega⟩ (by dsimp [i1]; omega) (by dsimp [i1]; omega)
      have hY3 : Y i1 ⟨j.val + 1, hj_lt⟩ = 0 :=
        ihd i1 ⟨j.val + 1, hj_lt⟩ (by dsimp [i1]; omega) (by dsimp [i1]; omega) (by dsimp; omega)
      rw [dif_pos hi1_pos, if_neg hi1_ne, dif_pos hi1_lt, dif_pos hj_pos, if_neg hj_ne,
        dif_pos hj_lt, h_i1_pred, hY1, hY2, hY3] at hce
      have hmul0 : A i1 i * Y i j = 0 := by linarith
      have hne : A i1 i ≠ 0 := NSSP6172.realizes_ne_zero hA (Or.inr (Or.inl rfl))
      exact (mul_eq_zero.mp hmul0).resolve_left hne

private lemma NSSP6172.odd_zero_ge {n : ℕ} {loop : Fin n}
    {A Y : Matrix (Fin n) (Fin n) ℝ}
    (hA : singleLoopDoublePath_Realizes loop A)
    (hYarc : ∀ i j, singleLoopDoublePath_arc loop i j → Y i j = 0)
    (hcomm : A * Y - Y * A = 0) :
    ∀ i j : Fin n, loop.val ≤ i.val → loop.val ≤ j.val → (i.val + j.val) % 2 = 1 → Y i j = 0 := by
  intro i j hli hlj hodd
  by_cases hlt : i.val < j.val
  · exact NSSP6172.odd_zero_ge_upper hA hYarc hcomm ((j.val - i.val - 1) / 2) i j hli (by omega)
  · have hAt : singleLoopDoublePath_Realizes loop A.transpose := by
      intro r c; rw [Matrix.transpose_apply, hA c r]; exact ⟨NSSP6172.arc_symm, NSSP6172.arc_symm⟩
    have hYtarc : ∀ r c, singleLoopDoublePath_arc loop r c → Y.transpose r c = 0 := by
      intro r c h; exact hYarc c r (NSSP6172.arc_symm h)
    have hcommt : A.transpose * Y.transpose - Y.transpose * A.transpose = 0 := by
      have h := congr_arg Matrix.transpose hcomm
      simpa [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_zero, sub_eq_zero,
        eq_comm] using h
    exact NSSP6172.odd_zero_ge_upper hAt hYtarc hcommt ((i.val - j.val - 1) / 2) j i hlj (by omega)

private lemma NSSP6172.odd_zero_le {n : ℕ} {loop : Fin n}
    {A Y : Matrix (Fin n) (Fin n) ℝ}
    (hA : singleLoopDoublePath_Realizes loop A)
    (hYarc : ∀ i j, singleLoopDoublePath_arc loop i j → Y i j = 0)
    (hcomm : A * Y - Y * A = 0) :
    ∀ i j : Fin n, i.val ≤ loop.val → j.val ≤ loop.val → (i.val + j.val) % 2 = 1 → Y i j = 0 := by
  intro i j hli hlj hodd
  have hAr := NSSP6172.revMat_realizes hA
  have hYrarc : ∀ r c, singleLoopDoublePath_arc loop.rev r c → NSSP6172.revMat Y r c = 0 := by
    intro r c h
    apply hYarc r.rev c.rev
    have h1 : singleLoopDoublePath_arc loop r.rev c.rev ↔
        singleLoopDoublePath_arc loop.rev r.rev.rev c.rev.rev := NSSP6172.arc_rev.symm
    exact h1.mpr (by simpa [Fin.rev_rev] using h)
  have hcommr : NSSP6172.revMat A * NSSP6172.revMat Y - NSSP6172.revMat Y * NSSP6172.revMat A = 0 := by
    rw [← NSSP6172.revMat_mul, ← NSSP6172.revMat_mul]
    ext r c
    have h := congr_fun (congr_fun hcomm r.rev) c.rev
    simpa [NSSP6172.revMat, Matrix.sub_apply] using h
  have h := NSSP6172.odd_zero_ge hAr hYrarc hcommr i.rev j.rev
    (by simp [Fin.val_rev]; omega) (by simp [Fin.val_rev]; omega) (by simp [Fin.val_rev]; omega)
  simpa [NSSP6172.revMat, Fin.rev_rev] using h

-- Row-zero propagation from row 0 downward
private lemma NSSP6172.zero_of_row_zero {n : ℕ} {loop : Fin n}
    {A Y : Matrix (Fin n) (Fin n) ℝ}
    (hA : singleLoopDoublePath_Realizes loop A)
    (hcomm : A * Y - Y * A = 0)
    (hrow0 : ∀ j : Fin n, ∀ h0 : 0 < n, Y ⟨0, h0⟩ j = 0) :
    Y = 0 := by
  suffices h : ∀ r : ℕ, ∀ i : Fin n, i.val ≤ r → ∀ j : Fin n, Y i j = 0 by
    ext i j; exact h i.val i le_rfl j
  intro r
  induction r with
  | zero =>
    intro i hi j
    have h0 : 0 < n := by omega
    have hi0 : i = ⟨0, h0⟩ := by ext; simp; omega
    rw [hi0]
    exact hrow0 j h0
  | succ r ih =>
    intro i hi j
    by_cases hir : i.val ≤ r
    · exact ih i hir j
    · let i0 : Fin n := ⟨r, by omega⟩
      have hce := NSSP6172.comm_entry hcomm i0 j
      rw [NSSP6172.mul_apply_eq hA, NSSP6172.mul_right_apply_eq hA] at hce
      have hi0_lt : i0.val + 1 < n := by dsimp [i0]; omega
      have h_i0_succ : (⟨i0.val + 1, hi0_lt⟩ : Fin n) = i := by ext; dsimp [i0]; omega
      have hL1 : (if h : 0 < i0.val then A i0 ⟨i0.val - 1, by omega⟩ * Y ⟨i0.val - 1, by omega⟩ j else 0) = 0 := by
        split_ifs with h
        · rw [ih ⟨i0.val - 1, by omega⟩ (by dsimp [i0]; omega) j, mul_zero]
        · rfl
      have hL2 : (if i0 = loop then A i0 i0 * Y i0 j else 0) = 0 := by
        split_ifs
        · rw [ih i0 (by dsimp [i0]; omega) j, mul_zero]
        · rfl
      have hR1 : (if h : 0 < j.val then Y i0 ⟨j.val - 1, by omega⟩ * A ⟨j.val - 1, by omega⟩ j else 0) = 0 := by
        split_ifs with h
        · rw [ih i0 (by dsimp [i0]; omega), zero_mul]
        · rfl
      have hR2 : (if j = loop then Y i0 j * A j j else 0) = 0 := by
        split_ifs
        · rw [ih i0 (by dsimp [i0]; omega), zero_mul]
        · rfl
      have hR3 : (if h : j.val + 1 < n then Y i0 ⟨j.val + 1, h⟩ * A ⟨j.val + 1, h⟩ j else 0) = 0 := by
        split_ifs with h
        · rw [ih i0 (by dsimp [i0]; omega), zero_mul]
        · rfl
      rw [hL1, hL2, hR1, hR2, hR3, dif_pos hi0_lt, h_i0_succ] at hce
      have hmul0 : A i0 i * Y i j = 0 := by linarith
      have hne : A i0 i ≠ 0 := NSSP6172.realizes_ne_zero hA (Or.inl (by dsimp [i0]; omega))
      exact (mul_eq_zero.mp hmul0).resolve_left hne

-- Part 2a: Requires when loop.val = 0
private lemma NSSP6172.requires_loop_zero {n : ℕ} (loop : Fin n) (hl : loop.val = 0) :
    singleLoopDoublePath_Requires loop := by
  intro A hA X hAX hcomm
  set Y := X.transpose
  have hYarc : ∀ i j, singleLoopDoublePath_arc loop i j → Y i j = 0 :=
    NSSP6172.zero_on_arc_of_hadamard hA hAX
  have hodd : ∀ i j : Fin n, (i.val + j.val) % 2 = 1 → Y i j = 0 := by
    intro i j ho
    exact NSSP6172.odd_zero_ge hA hYarc hcomm i j (by omega) (by omega) ho
  have hrow0 : ∀ j : Fin n, ∀ h0 : 0 < n, Y ⟨0, h0⟩ j = 0 := by
    intro j h0
    have hl0 : (⟨0, h0⟩ : Fin n) = loop := by ext; simp [hl]
    by_cases hj0 : j = loop
    · rw [hl0, hj0]; exact hYarc loop loop (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · by_cases hje : j.val % 2 = 1
      · exact hodd ⟨0, h0⟩ j (by dsimp; omega)
      · have hce := NSSP6172.comm_entry hcomm loop j
        rw [NSSP6172.mul_apply_eq hA, NSSP6172.mul_right_apply_eq hA] at hce
        have hl_notpos : ¬ (0 < loop.val) := by omega
        have hL3 : (if h : loop.val + 1 < n then A loop ⟨loop.val + 1, h⟩ * Y ⟨loop.val + 1, h⟩ j else 0) = 0 := by
          split_ifs with h
          · rw [hodd ⟨loop.val + 1, h⟩ j (by dsimp; omega), mul_zero]
          · rfl
        have hR1 : (if h : 0 < j.val then Y loop ⟨j.val - 1, by omega⟩ * A ⟨j.val - 1, by omega⟩ j else 0) = 0 := by
          split_ifs with h
          · rw [hodd loop ⟨j.val - 1, by omega⟩ (by dsimp; omega), zero_mul]
          · rfl
        have hR3 : (if h : j.val + 1 < n then Y loop ⟨j.val + 1, h⟩ * A ⟨j.val + 1, h⟩ j else 0) = 0 := by
          split_ifs with h
          · rw [hodd loop ⟨j.val + 1, h⟩ (by dsimp; omega), zero_mul]
          · rfl
        rw [dif_neg hl_notpos, if_pos rfl, hL3, hR1, if_neg hj0, hR3] at hce
        have hmul0 : A loop loop * Y loop j = 0 := by linarith
        have hne : A loop loop ≠ 0 := NSSP6172.realizes_ne_zero hA (Or.inr (Or.inr ⟨rfl, rfl⟩))
        rw [hl0]
        exact (mul_eq_zero.mp hmul0).resolve_left hne
  have hY0 : Y = 0 := NSSP6172.zero_of_row_zero hA hcomm hrow0
  ext i j
  have h := congr_fun (congr_fun hY0 j) i
  simpa [Y, Matrix.transpose_apply] using h

-- Part 2b: Requires when Even n and loop.val = 1
private lemma NSSP6172.requires_even_loop_one {n : ℕ} (loop : Fin n)
    (heven : Even n) (hl : loop.val = 1) :
    singleLoopDoublePath_Requires loop := by
  intro A hA X hAX hcomm
  set Y := X.transpose
  have hYarc : ∀ i j, singleLoopDoublePath_arc loop i j → Y i j = 0 :=
    NSSP6172.zero_on_arc_of_hadamard hA hAX
  have hodd_ge : ∀ i j : Fin n, 1 ≤ i.val → 1 ≤ j.val → (i.val + j.val) % 2 = 1 → Y i j = 0 := by
    intro i j hi hj ho
    exact NSSP6172.odd_zero_ge hA hYarc hcomm i j (by omega) (by omega) ho
  have hn0 : 0 < n := by omega
  let i0 : Fin n := ⟨0, hn0⟩
  have hrow0_odd : ∀ m : ℕ, ∀ h : 2 * m + 1 < n, Y i0 ⟨2 * m + 1, h⟩ = 0 := by
    intro m
    induction m with
    | zero =>
      intro h
      exact hYarc i0 ⟨1, h⟩ (Or.inl rfl)
    | succ m ih =>
      intro h
      let j2 : Fin n := ⟨2 * m + 2, by omega⟩
      have hce := NSSP6172.comm_entry hcomm i0 j2
      rw [NSSP6172.mul_apply_eq hA, NSSP6172.mul_right_apply_eq hA] at hce
      have hi0_notpos : ¬ (0 < i0.val) := by dsimp [i0]; omega
      have hi0_ne : i0 ≠ loop := by intro h'; have := congr_arg Fin.val h'; dsimp [i0] at this; omega
      have hi0_lt : i0.val + 1 < n := by dsimp [i0]; omega
      have hj2_pos : 0 < j2.val := by dsimp [j2]; omega
      have hj2_ne : j2 ≠ loop := by intro h'; have := congr_arg Fin.val h'; dsimp [j2] at this; omega
      have hj2_lt : j2.val + 1 < n := by dsimp [j2]; omega
      have hY1 : Y ⟨i0.val + 1, hi0_lt⟩ j2 = 0 :=
        hodd_ge ⟨i0.val + 1, hi0_lt⟩ j2 (by dsimp [i0]; omega) (by dsimp [j2]; omega) (by dsimp [i0, j2]; omega)
      have hY2 : Y i0 ⟨j2.val - 1, by omega⟩ = 0 := by
        have heq : (⟨j2.val - 1, by omega⟩ : Fin n) = ⟨2 * m + 1, by omega⟩ := by ext; simp [j2]
        rw [heq]; exact ih (by omega)
      have h_j2_succ : (⟨j2.val + 1, hj2_lt⟩ : Fin n) = ⟨2 * (m + 1) + 1, h⟩ := by ext; simp [j2]; omega
      rw [dif_neg hi0_notpos, if_neg hi0_ne, dif_pos hi0_lt, dif_pos hj2_pos, if_neg hj2_ne,
        dif_pos hj2_lt, hY1, hY2, h_j2_succ] at hce
      have hmul0 : Y i0 ⟨2 * (m + 1) + 1, h⟩ * A ⟨2 * (m + 1) + 1, h⟩ j2 = 0 := by linarith
      have hne : A ⟨2 * (m + 1) + 1, h⟩ j2 ≠ 0 :=
        NSSP6172.realizes_ne_zero hA (Or.inr (Or.inl (by dsimp [j2]; omega)))
      exact (mul_eq_zero.mp hmul0).resolve_right hne
  have hrow1 : ∀ j : Fin n, Y loop j = 0 := by
    intro j
    by_cases hj0 : j.val = 0
    · exact hYarc loop j (Or.inr (Or.inl (by omega)))
    · by_cases hje : j.val % 2 = 0
      · exact hodd_ge loop j (by omega) (by omega) (by omega)
      · by_cases hj1 : j = loop
        · rw [hj1]; exact hYarc loop loop (Or.inr (Or.inr ⟨rfl, rfl⟩))
        · have hce := NSSP6172.comm_entry hcomm loop j
          rw [NSSP6172.mul_apply_eq hA, NSSP6172.mul_right_apply_eq hA] at hce
          have hl_pos : 0 < loop.val := by omega
          have hL1 : Y ⟨loop.val - 1, by omega⟩ j = 0 := by
            have heq1 : (⟨loop.val - 1, by omega⟩ : Fin n) = i0 := by ext; simp [i0, hl]
            have heq2 : j = ⟨2 * (j.val / 2) + 1, by omega⟩ := by ext; simp; omega
            rw [heq1, heq2]; exact hrow0_odd (j.val / 2) (by omega)
          have hL3 : (if h : loop.val + 1 < n then A loop ⟨loop.val + 1, h⟩ * Y ⟨loop.val + 1, h⟩ j else 0) = 0 := by
            split_ifs with h
            · rw [hodd_ge ⟨loop.val + 1, h⟩ j (by dsimp; omega) (by omega) (by dsimp; omega), mul_zero]
            · rfl
          have hR1 : (if h : 0 < j.val then Y loop ⟨j.val - 1, by omega⟩ * A ⟨j.val - 1, by omega⟩ j else 0) = 0 := by
            split_ifs with h
            · rw [hodd_ge loop ⟨j.val - 1, by omega⟩ (by omega) (by dsimp; omega) (by dsimp; omega), zero_mul]
            · rfl
          have hR3 : (if h : j.val + 1 < n then Y loop ⟨j.val + 1, h⟩ * A ⟨j.val + 1, h⟩ j else 0) = 0 := by
            split_ifs with h
            · rw [hodd_ge loop ⟨j.val + 1, h⟩ (by omega) (by dsimp; omega) (by dsimp; omega), zero_mul]
            · rfl
          rw [dif_pos hl_pos, if_pos rfl, hL1, hL3, hR1, if_neg hj1, hR3] at hce
          have hmul0 : A loop loop * Y loop j = 0 := by linarith
          have hne : A loop loop ≠ 0 := NSSP6172.realizes_ne_zero hA (Or.inr (Or.inr ⟨rfl, rfl⟩))
          exact (mul_eq_zero.mp hmul0).resolve_left hne
  have hrow0_even : ∀ d : ℕ, ∀ j : Fin n, j.val % 2 = 0 → (n - 2 - j.val) / 2 = d → Y i0 j = 0 := by
    intro d
    induction d with
    | zero =>
      intro j hje hd
      have hj_odd_lt : j.val + 1 < n := by rcases heven with ⟨t, ht⟩; omega
      let j1 : Fin n := ⟨j.val + 1, hj_odd_lt⟩
      have hj1_top : ¬ (j1.val + 1 < n) := by dsimp [j1]; rcases heven with ⟨t, ht⟩; omega
      have hce := NSSP6172.comm_entry hcomm i0 j1
      rw [NSSP6172.mul_apply_eq hA, NSSP6172.mul_right_apply_eq hA] at hce
      have hi0_notpos : ¬ (0 < i0.val) := by dsimp [i0]; omega
      have hi0_ne : i0 ≠ loop := by intro h'; have := congr_arg Fin.val h'; dsimp [i0] at this; omega
      have hi0_lt : i0.val + 1 < n := by dsimp [i0]; omega
      have hj1_pos : 0 < j1.val := by dsimp [j1]; omega
      have h_i0_succ : (⟨i0.val + 1, hi0_lt⟩ : Fin n) = loop := by ext; simp [i0, hl]
      have h_j1_pred : (⟨j1.val - 1, by omega⟩ : Fin n) = j := by ext; simp [j1]
      have hR2 : (if j1 = loop then Y i0 j1 * A j1 j1 else 0) = 0 := by
        split_ifs with h
        · rw [h, hYarc i0 loop (Or.inl (by dsimp [i0]; omega)), zero_mul]
        · rfl
      rw [dif_neg hi0_notpos, if_neg hi0_ne, dif_pos hi0_lt, h_i0_succ, hrow1 j1,
        dif_pos hj1_pos, h_j1_pred, hR2, dif_neg hj1_top] at hce
      have hmul0 : Y i0 j * A j j1 = 0 := by linarith
      have hne : A j j1 ≠ 0 := NSSP6172.realizes_ne_zero hA (Or.inl rfl)
      exact (mul_eq_zero.mp hmul0).resolve_right hne
    | succ d ihd =>
      intro j hje hd
      have hj_odd_lt : j.val + 1 < n := by rcases heven with ⟨t, ht⟩; omega
      let j1 : Fin n := ⟨j.val + 1, hj_odd_lt⟩
      have hj1_lt : j1.val + 1 < n := by dsimp [j1]; rcases heven with ⟨t, ht⟩; omega
      have hce := NSSP6172.comm_entry hcomm i0 j1
      rw [NSSP6172.mul_apply_eq hA, NSSP6172.mul_right_apply_eq hA] at hce
      have hi0_notpos : ¬ (0 < i0.val) := by dsimp [i0]; omega
      have hi0_ne : i0 ≠ loop := by intro h'; have := congr_arg Fin.val h'; dsimp [i0] at this; omega
      have hi0_lt : i0.val + 1 < n := by dsimp [i0]; omega
      have hj1_pos : 0 < j1.val := by dsimp [j1]; omega
      have h_i0_succ : (⟨i0.val + 1, hi0_lt⟩ : Fin n) = loop := by ext; simp [i0, hl]
      have h_j1_pred : (⟨j1.val - 1, by omega⟩ : Fin n) = j := by ext; simp [j1]
      have hR2 : (if j1 = loop then Y i0 j1 * A j1 j1 else 0) = 0 := by
        split_ifs with h
        · rw [h, hYarc i0 loop (Or.inl (by dsimp [i0]; omega)), zero_mul]
        · rfl
      have hY3 : Y i0 ⟨j1.val + 1, hj1_lt⟩ = 0 :=
        ihd ⟨j1.val + 1, hj1_lt⟩ (by dsimp [j1]; omega) (by dsimp [j1]; rcases heven with ⟨t, ht⟩; omega)
      rw [dif_neg hi0_notpos, if_neg hi0_ne, dif_pos hi0_lt, h_i0_succ, hrow1 j1,
        dif_pos hj1_pos, h_j1_pred, hR2, dif_pos hj1_lt, hY3] at hce
      have hmul0 : Y i0 j * A j j1 = 0 := by linarith
      have hne : A j j1 ≠ 0 := NSSP6172.realizes_ne_zero hA (Or.inl rfl)
      exact (mul_eq_zero.mp hmul0).resolve_right hne
  have hrow0 : ∀ j : Fin n, ∀ h0 : 0 < n, Y ⟨0, h0⟩ j = 0 := by
    intro j _
    by_cases hje : j.val % 2 = 0
    · exact hrow0_even ((n - 2 - j.val) / 2) j hje rfl
    · have heq : j = ⟨2 * (j.val / 2) + 1, by omega⟩ := by ext; simp; omega
      rw [heq]; exact hrow0_odd (j.val / 2) (by omega)
  have hY0 : Y = 0 := NSSP6172.zero_of_row_zero hA hcomm hrow0
  ext i j
  have h := congr_fun (congr_fun hY0 j) i
  simpa [Y, Matrix.transpose_apply] using h

-- Part 3: Allows when Even n or Odd (loop.val + 1)
private def NSSP6172.skewPath (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j =>
    if i.val + 1 = j.val then 1
    else if j.val + 1 = i.val then -1
    else 0

private def NSSP6172.symPath (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j =>
    if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0

private lemma NSSP6172.skewPath_transpose (m : ℕ) :
    (NSSP6172.skewPath m).transpose = -NSSP6172.skewPath m := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, NSSP6172.skewPath, Matrix.of_apply]
  split_ifs <;> try omega
  all_goals ring

private lemma NSSP6172.symPath_transpose (m : ℕ) :
    (NSSP6172.symPath m).transpose = NSSP6172.symPath m := by
  ext i j
  simp only [Matrix.transpose_apply, NSSP6172.symPath, Matrix.of_apply]
  by_cases h1 : i.val + 1 = j.val
  · simp [h1]
  · by_cases h2 : j.val + 1 = i.val
    · simp [h2]
    · simp [h1, h2]

private lemma NSSP6172.skewPath_mul_apply {m r : ℕ} (Z : Matrix (Fin m) (Fin r) ℝ)
    (a : Fin m) (b : Fin r) :
    (NSSP6172.skewPath m * Z) a b =
      (if h : 0 < a.val then -Z ⟨a.val - 1, by omega⟩ b else 0) +
      (if h : a.val + 1 < m then Z ⟨a.val + 1, h⟩ b else 0) := by
  rw [Matrix.mul_apply]
  have hsum : ∀ k : Fin m, NSSP6172.skewPath m a k * Z k b =
      (if 0 < a.val ∧ k.val + 1 = a.val then -Z k b else 0) +
      (if a.val + 1 < m ∧ k.val = a.val + 1 then Z k b else 0) := by
    intro k
    simp only [NSSP6172.skewPath, Matrix.of_apply]
    by_cases h1 : a.val + 1 = k.val
    · have hlt : a.val + 1 < m := by omega
      have hnot : ¬ (0 < a.val ∧ k.val + 1 = a.val) := by omega
      simp [h1, hlt, hnot]
    · by_cases h2 : k.val + 1 = a.val
      · have h0 : 0 < a.val := by omega
        have hnot : ¬ (a.val + 1 < m ∧ k.val = a.val + 1) := by omega
        simp [h1, h2, h0, hnot]
      · have hnot1 : ¬ (0 < a.val ∧ k.val + 1 = a.val) := by omega
        have hnot2 : ¬ (a.val + 1 < m ∧ k.val = a.val + 1) := by omega
        simp [h1, h2, hnot1, hnot2]
  simp_rw [hsum, Finset.sum_add_distrib]
  congr 1
  · by_cases h0 : 0 < a.val
    · simp only [h0, true_and, dite_true]
      rw [Finset.sum_eq_single ⟨a.val - 1, by omega⟩]
      · simp [Nat.sub_add_cancel h0]
      · intro k _ hne; have : k.val + 1 ≠ a.val := by intro hk; apply hne; ext; simp; omega
        simp [this]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · simp [h0]
  · by_cases hlt : a.val + 1 < m
    · simp only [hlt, true_and, dite_true]
      rw [Finset.sum_eq_single ⟨a.val + 1, hlt⟩]
      · simp
      · intro k _ hne; have : k.val ≠ a.val + 1 := by intro hk; apply hne; ext; exact hk
        simp [this]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · simp [hlt]

private lemma NSSP6172.mul_symPath_apply {m r : ℕ} (Z : Matrix (Fin m) (Fin r) ℝ)
    (a : Fin m) (b : Fin r) :
    (Z * NSSP6172.symPath r) a b =
      (if h : 0 < b.val then Z a ⟨b.val - 1, by omega⟩ else 0) +
      (if h : b.val + 1 < r then Z a ⟨b.val + 1, h⟩ else 0) := by
  rw [Matrix.mul_apply]
  have hsum : ∀ k : Fin r, Z a k * NSSP6172.symPath r k b =
      (if 0 < b.val ∧ k.val + 1 = b.val then Z a k else 0) +
      (if b.val + 1 < r ∧ k.val = b.val + 1 then Z a k else 0) := by
    intro k
    simp only [NSSP6172.symPath, Matrix.of_apply]
    by_cases h1 : k.val + 1 = b.val
    · have h0 : 0 < b.val := by omega
      have hnot : ¬ (b.val + 1 < r ∧ k.val = b.val + 1) := by omega
      simp [h1, h0, hnot]
    · by_cases h2 : b.val + 1 = k.val
      · have hlt : b.val + 1 < r := by omega
        have hnot : ¬ (0 < b.val ∧ k.val + 1 = b.val) := by omega
        simp [h1, h2, hlt, hnot]
      · have hnot1 : ¬ (0 < b.val ∧ k.val + 1 = b.val) := by omega
        have hnot2 : ¬ (b.val + 1 < r ∧ k.val = b.val + 1) := by omega
        simp [h1, h2, hnot1, hnot2]
  simp_rw [hsum, Finset.sum_add_distrib]
  congr 1
  · by_cases h0 : 0 < b.val
    · simp only [h0, true_and, dite_true]
      rw [Finset.sum_eq_single ⟨b.val - 1, by omega⟩]
      · simp [Nat.sub_add_cancel h0]
      · intro k _ hne; have : k.val + 1 ≠ b.val := by intro hk; apply hne; ext; simp; omega
        simp [this]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · simp [h0]
  · by_cases hlt : b.val + 1 < r
    · simp only [hlt, true_and, dite_true]
      rw [Finset.sum_eq_single ⟨b.val + 1, hlt⟩]
      · simp
      · intro k _ hne; have : k.val ≠ b.val + 1 := by intro hk; apply hne; ext; exact hk
        simp [this]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · simp [hlt]

private lemma NSSP6172.skewPath_mul_vec_eq_zero {m : ℕ} (hm : Even m) (v : Fin m → ℝ)
    (hv : ∀ i : Fin m, ∑ j : Fin m, NSSP6172.skewPath m i j * v j = 0) :
    ∀ i : Fin m, v i = 0 := by
  have hstep : ∀ i : Fin m,
      (if h : 0 < i.val then -v ⟨i.val - 1, by omega⟩ else 0) +
      (if h : i.val + 1 < m then v ⟨i.val + 1, h⟩ else 0) = 0 := by
    intro i
    have h := NSSP6172.skewPath_mul_apply (Matrix.of fun (r : Fin m) (_ : Fin 1) => v r) i ⟨0, Nat.one_pos⟩
    simp only [Matrix.mul_apply, Matrix.of_apply] at h
    rw [← h]; exact hv i
  have hodd : ∀ t : ℕ, ∀ h : 2 * t + 1 < m, v ⟨2 * t + 1, h⟩ = 0 := by
    intro t
    induction t with
    | zero =>
      intro h
      have hs := hstep ⟨0, by omega⟩
      have h0 : ¬ (0 < (⟨0, by omega⟩ : Fin m).val) := by simp
      have hlt : (⟨0, by omega⟩ : Fin m).val + 1 < m := by simp; omega
      rw [dif_neg h0, dif_pos hlt] at hs
      simpa using hs
    | succ t ih =>
      intro h
      have hs := hstep ⟨2 * t + 2, by omega⟩
      have h0 : 0 < (⟨2 * t + 2, by omega⟩ : Fin m).val := by simp
      have hlt : (⟨2 * t + 2, by omega⟩ : Fin m).val + 1 < m := by simp; omega
      rw [dif_pos h0, dif_pos hlt] at hs
      have hp : (⟨(⟨2 * t + 2, by omega⟩ : Fin m).val - 1, by omega⟩ : Fin m) = ⟨2 * t + 1, by omega⟩ := by
        ext; simp
      have hq : (⟨(⟨2 * t + 2, by omega⟩ : Fin m).val + 1, hlt⟩ : Fin m) = ⟨2 * (t + 1) + 1, h⟩ := by
        ext; simp; omega
      rw [hp, hq, ih (by omega)] at hs
      linarith
  have heven : ∀ d : ℕ, ∀ i : Fin m, i.val % 2 = 0 → (m - 2 - i.val) / 2 = d → v i = 0 := by
    intro d
    induction d with
    | zero =>
      intro i hi hd
      have hlt : i.val + 1 < m := by rcases hm with ⟨r, hr⟩; omega
      have hs := hstep ⟨i.val + 1, hlt⟩
      have h0 : 0 < (⟨i.val + 1, hlt⟩ : Fin m).val := by simp
      have htop : ¬ ((⟨i.val + 1, hlt⟩ : Fin m).val + 1 < m) := by simp; rcases hm with ⟨r, hr⟩; omega
      rw [dif_pos h0, dif_neg htop] at hs
      have hp : (⟨(⟨i.val + 1, hlt⟩ : Fin m).val - 1, by omega⟩ : Fin m) = i := by ext; simp
      rw [hp] at hs
      linarith
    | succ d ih =>
      intro i hi hd
      have hlt : i.val + 1 < m := by rcases hm with ⟨r, hr⟩; omega
      have hlt2 : i.val + 1 + 1 < m := by rcases hm with ⟨r, hr⟩; omega
      have hs := hstep ⟨i.val + 1, hlt⟩
      have h0 : 0 < (⟨i.val + 1, hlt⟩ : Fin m).val := by simp
      have hlt2' : (⟨i.val + 1, hlt⟩ : Fin m).val + 1 < m := by simp; exact hlt2
      rw [dif_pos h0, dif_pos hlt2'] at hs
      have hp : (⟨(⟨i.val + 1, hlt⟩ : Fin m).val - 1, by omega⟩ : Fin m) = i := by ext; simp
      have hv2 : v ⟨(⟨i.val + 1, hlt⟩ : Fin m).val + 1, hlt2'⟩ = 0 :=
        ih ⟨(⟨i.val + 1, hlt⟩ : Fin m).val + 1, hlt2'⟩ (by simp; omega) (by simp; rcases hm with ⟨r, hr⟩; omega)
      rw [hp, hv2] at hs
      linarith
  intro i
  by_cases hi : i.val % 2 = 0
  · exact heven ((m - 2 - i.val) / 2) i hi rfl
  · have heq : i = ⟨2 * (i.val / 2) + 1, by omega⟩ := by ext; simp; omega
    rw [heq]; exact hodd (i.val / 2) (by omega)

private lemma NSSP6172.sylvester_skew_sym_zero {m r : ℕ} (hm : Even m)
    (Z : Matrix (Fin m) (Fin r) ℝ)
    (hZ : NSSP6172.skewPath m * (NSSP6172.skewPath m * Z) =
          (Z * NSSP6172.symPath r) * NSSP6172.symPath r) :
    Z = 0 := by
  let L := NSSP6172.skewPath m
  let R := NSSP6172.symPath r
  have hLt : L.transpose = -L := NSSP6172.skewPath_transpose m
  have hRt : R.transpose = R := NSSP6172.symPath_transpose r
  have hLHS : ∑ i : Fin m, ∑ j : Fin r, (L * Z) i j ^ 2 =
      - ∑ i : Fin m, ∑ j : Fin r, Z i j * (L * (L * Z)) i j := by
    have h1 : ∀ j : Fin r, ∑ i : Fin m, (L * Z) i j ^ 2 =
        - ∑ i : Fin m, Z i j * (L * (L * Z)) i j := by
      intro j
      calc ∑ i : Fin m, (L * Z) i j ^ 2
          = ∑ i : Fin m, (∑ k : Fin m, L i k * Z k j) * (L * Z) i j := by
              apply Finset.sum_congr rfl; intro i _; rw [sq, Matrix.mul_apply]
        _ = ∑ i : Fin m, ∑ k : Fin m, L i k * Z k j * (L * Z) i j := by
              apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_mul]
        _ = ∑ k : Fin m, ∑ i : Fin m, Z k j * (L i k * (L * Z) i j) := by
              rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro k _
              apply Finset.sum_congr rfl; intro i _; ring
        _ = ∑ k : Fin m, Z k j * ∑ i : Fin m, (-L k i) * (L * Z) i j := by
              apply Finset.sum_congr rfl; intro k _
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
              have hlk : L i k = -L k i := by
                have := congr_fun (congr_fun hLt k) i
                simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
              rw [hlk]
        _ = - ∑ k : Fin m, Z k j * (L * (L * Z)) k j := by
              rw [← Finset.sum_neg_distrib]
              apply Finset.sum_congr rfl; intro k _
              rw [Matrix.mul_apply]
              simp_rw [neg_mul, Finset.sum_neg_distrib, mul_neg]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    calc ∑ j : Fin r, ∑ i : Fin m, (L * Z) i j ^ 2
        = ∑ j : Fin r, (- ∑ i : Fin m, Z i j * (L * (L * Z)) i j) := by
            apply Finset.sum_congr rfl; intro j _; exact h1 j
      _ = ∑ i : Fin m, -(∑ j : Fin r, Z i j * (L * (L * Z)) i j) := by
            simp_rw [← Finset.sum_neg_distrib]; rw [Finset.sum_comm]
  have hRHS : ∑ i : Fin m, ∑ j : Fin r, (Z * R) i j ^ 2 =
      ∑ i : Fin m, ∑ j : Fin r, Z i j * ((Z * R) * R) i j := by
    apply Finset.sum_congr rfl; intro i _
    calc ∑ j : Fin r, (Z * R) i j ^ 2
        = ∑ j : Fin r, (∑ k : Fin r, Z i k * R k j) * (Z * R) i j := by
            apply Finset.sum_congr rfl; intro j _; rw [sq, Matrix.mul_apply]
      _ = ∑ j : Fin r, ∑ k : Fin r, Z i k * R k j * (Z * R) i j := by
            apply Finset.sum_congr rfl; intro j _; rw [Finset.sum_mul]
      _ = ∑ k : Fin r, ∑ j : Fin r, Z i k * ((Z * R) i j * R j k) := by
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro k _
            apply Finset.sum_congr rfl; intro j _
            have hrk : R k j = R j k := by
              have := congr_fun (congr_fun hRt j) k
              simpa [Matrix.transpose_apply] using this
            rw [hrk]; ring
      _ = ∑ k : Fin r, Z i k * ((Z * R) * R) i k := by
            apply Finset.sum_congr rfl; intro k _
            rw [← Finset.mul_sum, Matrix.mul_apply]
  have hsum_nonneg1 : 0 ≤ ∑ i : Fin m, ∑ j : Fin r, (L * Z) i j ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum_nonneg2 : 0 ≤ ∑ i : Fin m, ∑ j : Fin r, (Z * R) i j ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum_eq : ∑ i : Fin m, ∑ j : Fin r, (L * Z) i j ^ 2 =
      - ∑ i : Fin m, ∑ j : Fin r, (Z * R) i j ^ 2 := by
    rw [hLHS, hZ, ← hRHS]
  have hLZ_sq : ∑ i : Fin m, ∑ j : Fin r, (L * Z) i j ^ 2 = 0 := by linarith
  have hLZ : ∀ i j, (L * Z) i j = 0 := by
    intro i j
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
      Finset.sum_nonneg fun b _ => sq_nonneg ((L * Z) a b))).mp hLZ_sq i (Finset.mem_univ i)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
      sq_nonneg ((L * Z) i b))).mp h1 j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp h2
  ext i j
  exact NSSP6172.skewPath_mul_vec_eq_zero hm (fun k => Z k j) (fun k => hLZ k j) i

private def NSSP6172.witnessA {n : ℕ} (loop : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if i.val + 1 = j.val then 1
    else if j.val + 1 = i.val then (if j.val < loop.val then -1 else 1)
    else if i = loop ∧ j = loop then 1
    else 0

private lemma NSSP6172.witnessA_realizes {n : ℕ} (loop : Fin n) :
    singleLoopDoublePath_Realizes loop (NSSP6172.witnessA loop) := by
  intro i j
  simp only [NSSP6172.witnessA, Matrix.of_apply, singleLoopDoublePath_arc]
  by_cases h1 : i.val + 1 = j.val
  · simp [h1]
  · by_cases h2 : j.val + 1 = i.val
    · simp only [h1, h2, ite_true, ite_false, false_or, true_or, iff_true]
      split_ifs <;> norm_num
    · by_cases h3 : i = loop ∧ j = loop
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]

private lemma NSSP6172.allows_of_even_loop {n : ℕ} (loop : Fin n) (heven : Even loop.val) :
    singleLoopDoublePath_Allows loop := by
  refine ⟨NSSP6172.witnessA loop, NSSP6172.witnessA_realizes loop, ?_⟩
  intro X hAX hcomm
  set A := NSSP6172.witnessA loop
  have hA : singleLoopDoublePath_Realizes loop A := NSSP6172.witnessA_realizes loop
  set Y := X.transpose
  have hYarc : ∀ i j, singleLoopDoublePath_arc loop i j → Y i j = 0 :=
    NSSP6172.zero_on_arc_of_hadamard hA hAX
  have hodd_le : ∀ i j : Fin n, i.val ≤ loop.val → j.val ≤ loop.val →
      (i.val + j.val) % 2 = 1 → Y i j = 0 :=
    NSSP6172.odd_zero_le hA hYarc hcomm
  have hodd_ge : ∀ i j : Fin n, loop.val ≤ i.val → loop.val ≤ j.val →
      (i.val + j.val) % 2 = 1 → Y i j = 0 :=
    NSSP6172.odd_zero_ge hA hYarc hcomm
  have hcrossLR : ∀ W : Matrix (Fin n) (Fin n) ℝ,
      (∀ j : Fin n, W loop j = 0) →
      (∀ i : Fin n, W i loop = 0) →
      (∀ i j : Fin n, i.val < loop.val → loop.val < j.val → (A * W) i j = (W * A) i j) →
      ∀ i j : Fin n, i.val < loop.val → loop.val < j.val → W i j = 0 := by
    intro W hWrow hWcol hWcomm
    let Z : Matrix (Fin loop.val) (Fin (n - 1 - loop.val)) ℝ := Matrix.of fun a b =>
      W ⟨a.val, by omega⟩ ⟨loop.val + 1 + b.val, by omega⟩
    have hLZ_ZR : NSSP6172.skewPath loop.val * Z = Z * NSSP6172.symPath (n - 1 - loop.val) := by
      ext a b
      rw [NSSP6172.skewPath_mul_apply, NSSP6172.mul_symPath_apply]
      let i : Fin n := ⟨a.val, by omega⟩
      let j : Fin n := ⟨loop.val + 1 + b.val, by omega⟩
      have hce := hWcomm i j (by dsimp [i]; omega) (by dsimp [j]; omega)
      rw [NSSP6172.mul_apply_eq hA, NSSP6172.mul_right_apply_eq hA] at hce
      have hi_ne : i ≠ loop := by intro h; have := congr_arg Fin.val h; dsimp [i] at this; omega
      have hi_lt : i.val + 1 < n := by dsimp [i]; omega
      have hj_pos : 0 < j.val := by dsimp [j]; omega
      have hj_ne : j ≠ loop := by intro h; have := congr_arg Fin.val h; dsimp [j] at this; omega
      rw [if_neg hi_ne, dif_pos hi_lt, dif_pos hj_pos, if_neg hj_ne] at hce
      have hL1 : (if h : 0 < i.val then A i ⟨i.val - 1, by omega⟩ * W ⟨i.val - 1, by omega⟩ j else 0) =
          if h : 0 < a.val then -Z ⟨a.val - 1, by omega⟩ b else 0 := by
        by_cases h0 : 0 < a.val
        · have h0' : 0 < i.val := h0
          rw [dif_pos h0', dif_pos h0]
          have hA1 : A i ⟨i.val - 1, by omega⟩ = -1 := by
            simp only [A, NSSP6172.witnessA, Matrix.of_apply, i]
            rw [if_neg (by omega), if_pos (by omega), if_pos (by omega)]
          rw [hA1]; dsimp [Z, i, j]; ring
        · have h0' : ¬ (0 < i.val) := h0
          rw [dif_neg h0', dif_neg h0]
      have hL2 : A i ⟨i.val + 1, hi_lt⟩ * W ⟨i.val + 1, hi_lt⟩ j =
          if h : a.val + 1 < loop.val then Z ⟨a.val + 1, h⟩ b else 0 := by
        by_cases hlt : a.val + 1 < loop.val
        · rw [dif_pos hlt]
          have hA2 : A i ⟨i.val + 1, hi_lt⟩ = 1 := by
            simp [A, NSSP6172.witnessA, i]
          rw [hA2]; dsimp [Z, i, j]; ring
        · rw [dif_neg hlt]
          have heq : (⟨i.val + 1, hi_lt⟩ : Fin n) = loop := by ext; dsimp [i]; omega
          rw [heq, hWrow j, mul_zero]
      have hR1 : W i ⟨j.val - 1, by omega⟩ * A ⟨j.val - 1, by omega⟩ j =
          if h : 0 < b.val then Z a ⟨b.val - 1, by omega⟩ else 0 := by
        by_cases h0 : 0 < b.val
        · rw [dif_pos h0]
          have hA3 : A ⟨j.val - 1, by omega⟩ j = 1 := by
            simp only [A, NSSP6172.witnessA, Matrix.of_apply, j]
            rw [if_pos (by omega)]
          have hj_eq : (⟨j.val - 1, by omega⟩ : Fin n) = ⟨loop.val + 1 + (b.val - 1), by omega⟩ := by
            ext; dsimp [j]; omega
          rw [hA3, hj_eq]; dsimp [Z, i]; ring
        · rw [dif_neg h0]
          have heq : (⟨j.val - 1, by omega⟩ : Fin n) = loop := by ext; dsimp [j]; omega
          rw [heq, hWcol i, zero_mul]
      have hR2 : (if h : j.val + 1 < n then W i ⟨j.val + 1, h⟩ * A ⟨j.val + 1, h⟩ j else 0) =
          if h : b.val + 1 < n - 1 - loop.val then Z a ⟨b.val + 1, h⟩ else 0 := by
        by_cases hlt : b.val + 1 < n - 1 - loop.val
        · have hlt' : j.val + 1 < n := by dsimp [j]; omega
          rw [dif_pos hlt', dif_pos hlt]
          have hA4 : A ⟨j.val + 1, hlt'⟩ j = 1 := by
            simp only [A, NSSP6172.witnessA, Matrix.of_apply, j]
            rw [if_neg (by omega), ite_true, if_neg (by omega)]
          have hj_eq : (⟨j.val + 1, hlt'⟩ : Fin n) = ⟨loop.val + 1 + (b.val + 1), by omega⟩ := by
            ext; dsimp [j]; omega
          rw [hA4, hj_eq]; dsimp [Z, i]; ring
        · have hlt' : ¬ (j.val + 1 < n) := by dsimp [j]; omega
          rw [dif_neg hlt', dif_neg hlt]
      rw [hL1, hL2, hR1, hR2] at hce
      linarith
    have hZ2 : NSSP6172.skewPath loop.val * (NSSP6172.skewPath loop.val * Z) =
        (Z * NSSP6172.symPath (n - 1 - loop.val)) * NSSP6172.symPath (n - 1 - loop.val) := by
      rw [hLZ_ZR, ← Matrix.mul_assoc, hLZ_ZR]
    have hZ0 := NSSP6172.sylvester_skew_sym_zero heven Z hZ2
    intro i j hi hj
    have h := congr_fun (congr_fun hZ0 ⟨i.val, hi⟩) ⟨j.val - (loop.val + 1), by omega⟩
    have hj_eq : (⟨loop.val + 1 + (j.val - (loop.val + 1)), by omega⟩ : Fin n) = j := by ext; simp; omega
    simpa [Z, hj_eq] using h
  have hcrossRL : ∀ W : Matrix (Fin n) (Fin n) ℝ,
      (∀ j : Fin n, W loop j = 0) →
      (∀ i : Fin n, W i loop = 0) →
      (∀ i j : Fin n, loop.val < i.val → j.val < loop.val → (A * W) i j = (W * A) i j) →
      ∀ i j : Fin n, loop.val < i.val → j.val < loop.val → W i j = 0 := by
    intro W hWrow hWcol hWcomm
    let Z : Matrix (Fin loop.val) (Fin (n - 1 - loop.val)) ℝ := Matrix.of fun a b =>
      W ⟨loop.val + 1 + b.val, by omega⟩ ⟨a.val, by omega⟩
    have hLZ_ZR : -(NSSP6172.skewPath loop.val * Z) = Z * NSSP6172.symPath (n - 1 - loop.val) := by
      ext a b
      rw [Matrix.neg_apply, NSSP6172.skewPath_mul_apply, NSSP6172.mul_symPath_apply]
      let i : Fin n := ⟨loop.val + 1 + b.val, by omega⟩
      let j : Fin n := ⟨a.val, by omega⟩
      have hce := hWcomm i j (by dsimp [i]; omega) (by dsimp [j]; omega)
      rw [NSSP6172.mul_apply_eq hA, NSSP6172.mul_right_apply_eq hA] at hce
      have hi_pos : 0 < i.val := by dsimp [i]; omega
      have hi_ne : i ≠ loop := by intro h; have := congr_arg Fin.val h; dsimp [i] at this; omega
      have hj_ne : j ≠ loop := by intro h; have := congr_arg Fin.val h; dsimp [j] at this; omega
      have hj_lt : j.val + 1 < n := by dsimp [j]; omega
      rw [dif_pos hi_pos, if_neg hi_ne, if_neg hj_ne, dif_pos hj_lt] at hce
      have hL1 : A i ⟨i.val - 1, by omega⟩ * W ⟨i.val - 1, by omega⟩ j =
          if h : 0 < b.val then Z a ⟨b.val - 1, by omega⟩ else 0 := by
        by_cases h0 : 0 < b.val
        · rw [dif_pos h0]
          have hA1 : A i ⟨i.val - 1, by omega⟩ = 1 := by
            simp only [A, NSSP6172.witnessA, Matrix.of_apply, i]
            rw [if_neg (by omega), if_pos (by omega), if_neg (by omega)]
          have hi_eq : (⟨i.val - 1, by omega⟩ : Fin n) = ⟨loop.val + 1 + (b.val - 1), by omega⟩ := by
            ext; dsimp [i]; omega
          rw [hA1, hi_eq]; dsimp [Z, j]; ring
        · rw [dif_neg h0]
          have heq : (⟨i.val - 1, by omega⟩ : Fin n) = loop := by ext; dsimp [i]; omega
          rw [heq, hWrow j, mul_zero]
      have hL2 : (if h : i.val + 1 < n then A i ⟨i.val + 1, h⟩ * W ⟨i.val + 1, h⟩ j else 0) =
          if h : b.val + 1 < n - 1 - loop.val then Z a ⟨b.val + 1, h⟩ else 0 := by
        by_cases hlt : b.val + 1 < n - 1 - loop.val
        · have hlt' : i.val + 1 < n := by dsimp [i]; omega
          rw [dif_pos hlt', dif_pos hlt]
          have hA2 : A i ⟨i.val + 1, hlt'⟩ = 1 := by
            simp [A, NSSP6172.witnessA, i]
          have hi_eq : (⟨i.val + 1, hlt'⟩ : Fin n) = ⟨loop.val + 1 + (b.val + 1), by omega⟩ := by
            ext; dsimp [i]; omega
          rw [hA2, hi_eq]; dsimp [Z, j]; ring
        · have hlt' : ¬ (i.val + 1 < n) := by dsimp [i]; omega
          rw [dif_neg hlt', dif_neg hlt]
      have hR1 : (if h : 0 < j.val then W i ⟨j.val - 1, by omega⟩ * A ⟨j.val - 1, by omega⟩ j else 0) =
          if h : 0 < a.val then Z ⟨a.val - 1, by omega⟩ b else 0 := by
        by_cases h0 : 0 < a.val
        · have h0' : 0 < j.val := h0
          rw [dif_pos h0', dif_pos h0]
          have hA3 : A ⟨j.val - 1, by omega⟩ j = 1 := by
            simp only [A, NSSP6172.witnessA, Matrix.of_apply, j]
            rw [if_pos (by omega)]
          rw [hA3]; dsimp [Z, i, j]; ring
        · have h0' : ¬ (0 < j.val) := h0
          rw [dif_neg h0', dif_neg h0]
      have hR2 : W i ⟨j.val + 1, hj_lt⟩ * A ⟨j.val + 1, hj_lt⟩ j =
          if h : a.val + 1 < loop.val then -Z ⟨a.val + 1, h⟩ b else 0 := by
        by_cases hlt : a.val + 1 < loop.val
        · rw [dif_pos hlt]
          have hA4 : A ⟨j.val + 1, hj_lt⟩ j = -1 := by
            simp only [A, NSSP6172.witnessA, Matrix.of_apply, j]
            rw [if_neg (by omega), ite_true, if_pos (by omega)]
          rw [hA4]; dsimp [Z, i, j]; ring
        · rw [dif_neg hlt]
          have heq : (⟨j.val + 1, hj_lt⟩ : Fin n) = loop := by ext; dsimp [j]; omega
          rw [heq, hWcol i, zero_mul]
      rw [hL1, hL2, hR1, hR2] at hce
      have hneg : -(if h : 0 < a.val then -Z ⟨a.val - 1, by omega⟩ b else 0) =
          if h : 0 < a.val then Z ⟨a.val - 1, by omega⟩ b else 0 := by
        split_ifs <;> ring
      have hneg2 : -(if h : a.val + 1 < loop.val then Z ⟨a.val + 1, h⟩ b else 0) =
          if h : a.val + 1 < loop.val then -Z ⟨a.val + 1, h⟩ b else 0 := by
        split_ifs <;> ring
      linarith
    have hZ2 : NSSP6172.skewPath loop.val * (NSSP6172.skewPath loop.val * Z) =
        (Z * NSSP6172.symPath (n - 1 - loop.val)) * NSSP6172.symPath (n - 1 - loop.val) := by
      have h1 : NSSP6172.skewPath loop.val * Z = -(Z * NSSP6172.symPath (n - 1 - loop.val)) := by
        rw [← hLZ_ZR, neg_neg]
      rw [h1, Matrix.mul_neg, ← Matrix.mul_assoc, h1, Matrix.neg_mul, neg_neg]
    have hZ0 := NSSP6172.sylvester_skew_sym_zero heven Z hZ2
    intro i j hi hj
    have h := congr_fun (congr_fun hZ0 ⟨j.val, hj⟩) ⟨i.val - (loop.val + 1), by omega⟩
    have hi_eq : (⟨loop.val + 1 + (i.val - (loop.val + 1)), by omega⟩ : Fin n) = i := by ext; simp; omega
    simpa [Z, hi_eq] using h
  -- Step 1: O (odd-parity part of Y) vanishes everywhere
  let O : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    if (i.val + j.val) % 2 = 1 then Y i j else 0
  have hOrow : ∀ j : Fin n, O loop j = 0 := by
    intro j
    simp only [O, Matrix.of_apply]
    split_ifs with h
    · by_cases hj : j.val ≤ loop.val
      · exact hodd_le loop j le_rfl hj h
      · exact hodd_ge loop j le_rfl (by omega) h
    · rfl
  have hOcol : ∀ i : Fin n, O i loop = 0 := by
    intro i
    simp only [O, Matrix.of_apply]
    split_ifs with h
    · by_cases hi : i.val ≤ loop.val
      · exact hodd_le i loop hi le_rfl h
      · exact hodd_ge i loop (by omega) le_rfl h
    · rfl
  have hOcomm_off : ∀ i j : Fin n, i ≠ loop → j ≠ loop → (A * O) i j = (O * A) i j := by
    intro i j hi hj
    rw [NSSP6172.mul_apply_eq hA, NSSP6172.mul_right_apply_eq hA, if_neg hi, if_neg hj]
    by_cases hp : (i.val + j.val) % 2 = 0
    · have hce := NSSP6172.comm_entry hcomm i j
      rw [NSSP6172.mul_apply_eq hA, NSSP6172.mul_right_apply_eq hA, if_neg hi, if_neg hj] at hce
      have h1 : (if h : 0 < i.val then A i ⟨i.val - 1, by omega⟩ * O ⟨i.val - 1, by omega⟩ j else 0) =
          (if h : 0 < i.val then A i ⟨i.val - 1, by omega⟩ * Y ⟨i.val - 1, by omega⟩ j else 0) := by
        split_ifs with h; · dsimp [O]; rw [if_pos (by omega)]
        · rfl
      have h2 : (if h : i.val + 1 < n then A i ⟨i.val + 1, h⟩ * O ⟨i.val + 1, h⟩ j else 0) =
          (if h : i.val + 1 < n then A i ⟨i.val + 1, h⟩ * Y ⟨i.val + 1, h⟩ j else 0) := by
        split_ifs with h; · dsimp [O]; rw [if_pos (by omega)]
        · rfl
      have h3 : (if h : 0 < j.val then O i ⟨j.val - 1, by omega⟩ * A ⟨j.val - 1, by omega⟩ j else 0) =
          (if h : 0 < j.val then Y i ⟨j.val - 1, by omega⟩ * A ⟨j.val - 1, by omega⟩ j else 0) := by
        split_ifs with h; · dsimp [O]; rw [if_pos (by omega)]
        · rfl
      have h4 : (if h : j.val + 1 < n then O i ⟨j.val + 1, h⟩ * A ⟨j.val + 1, h⟩ j else 0) =
          (if h : j.val + 1 < n then Y i ⟨j.val + 1, h⟩ * A ⟨j.val + 1, h⟩ j else 0) := by
        split_ifs with h; · dsimp [O]; rw [if_pos (by omega)]
        · rfl
      rw [h1, h2, h3, h4]; exact hce
    · have h1 : (if h : 0 < i.val then A i ⟨i.val - 1, by omega⟩ * O ⟨i.val - 1, by omega⟩ j else 0) = 0 := by
        split_ifs with h; · dsimp [O]; rw [if_neg (by omega), mul_zero]
        · rfl
      have h2 : (if h : i.val + 1 < n then A i ⟨i.val + 1, h⟩ * O ⟨i.val + 1, h⟩ j else 0) = 0 := by
        split_ifs with h; · dsimp [O]; rw [if_neg (by omega), mul_zero]
        · rfl
      have h3 : (if h : 0 < j.val then O i ⟨j.val - 1, by omega⟩ * A ⟨j.val - 1, by omega⟩ j else 0) = 0 := by
        split_ifs with h; · dsimp [O]; rw [if_neg (by omega), zero_mul]
        · rfl
      have h4 : (if h : j.val + 1 < n then O i ⟨j.val + 1, h⟩ * A ⟨j.val + 1, h⟩ j else 0) = 0 := by
        split_ifs with h; · dsimp [O]; rw [if_neg (by omega), zero_mul]
        · rfl
      rw [h1, h2, h3, h4]
  have hO_LR := hcrossLR O hOrow hOcol (fun i j hi hj =>
    hOcomm_off i j (by intro h; subst h; omega) (by intro h; subst h; omega))
  have hO_RL := hcrossRL O hOrow hOcol (fun i j hi hj =>
    hOcomm_off i j (by intro h; subst h; omega) (by intro h; subst h; omega))
  have hodd_all : ∀ i j : Fin n, (i.val + j.val) % 2 = 1 → Y i j = 0 := by
    intro i j ho
    by_cases hi : i.val ≤ loop.val
    · by_cases hj : j.val ≤ loop.val
      · exact hodd_le i j hi hj ho
      · by_cases him : i.val = loop.val
        · have heq : i = loop := by ext; exact him
          rw [heq]; have := hOrow j; dsimp [O] at this; rw [if_pos (by rw [← heq]; exact ho)] at this; exact this
        · have := hO_LR i j (by omega) (by omega); dsimp [O] at this; rw [if_pos ho] at this; exact this
    · by_cases hj : j.val < loop.val
      · have := hO_RL i j (by omega) hj; dsimp [O] at this; rw [if_pos ho] at this; exact this
      · exact hodd_ge i j (by omega) (by omega) ho
  -- Step 2: Row loop and col loop of Y vanish
  have hYrow : ∀ j : Fin n, Y loop j = 0 := by
    intro j
    by_cases hj : j = loop
    · rw [hj]; exact hYarc loop loop (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · by_cases ho : (loop.val + j.val) % 2 = 1
      · exact hodd_all loop j ho
      · have hce := NSSP6172.comm_entry hcomm loop j
        rw [NSSP6172.mul_apply_eq hA, NSSP6172.mul_right_apply_eq hA, if_pos rfl, if_neg hj] at hce
        have h1 : (if h : 0 < loop.val then A loop ⟨loop.val - 1, by omega⟩ * Y ⟨loop.val - 1, by omega⟩ j else 0) = 0 := by
          split_ifs with h; · rw [hodd_all ⟨loop.val - 1, by omega⟩ j (by dsimp; omega), mul_zero]
          · rfl
        have h2 : (if h : loop.val + 1 < n then A loop ⟨loop.val + 1, h⟩ * Y ⟨loop.val + 1, h⟩ j else 0) = 0 := by
          split_ifs with h; · rw [hodd_all ⟨loop.val + 1, h⟩ j (by dsimp; omega), mul_zero]
          · rfl
        have h3 : (if h : 0 < j.val then Y loop ⟨j.val - 1, by omega⟩ * A ⟨j.val - 1, by omega⟩ j else 0) = 0 := by
          split_ifs with h; · rw [hodd_all loop ⟨j.val - 1, by omega⟩ (by dsimp; omega), zero_mul]
          · rfl
        have h4 : (if h : j.val + 1 < n then Y loop ⟨j.val + 1, h⟩ * A ⟨j.val + 1, h⟩ j else 0) = 0 := by
          split_ifs with h; · rw [hodd_all loop ⟨j.val + 1, h⟩ (by dsimp; omega), zero_mul]
          · rfl
        rw [h1, h2, h3, h4] at hce
        have hmul0 : A loop loop * Y loop j = 0 := by linarith
        have hne : A loop loop ≠ 0 := NSSP6172.realizes_ne_zero hA (Or.inr (Or.inr ⟨rfl, rfl⟩))
        exact (mul_eq_zero.mp hmul0).resolve_left hne
  have hYcol : ∀ i : Fin n, Y i loop = 0 := by
    intro i
    by_cases hi : i = loop
    · rw [hi]; exact hYarc loop loop (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · by_cases ho : (i.val + loop.val) % 2 = 1
      · exact hodd_all i loop ho
      · have hce := NSSP6172.comm_entry hcomm i loop
        rw [NSSP6172.mul_apply_eq hA, NSSP6172.mul_right_apply_eq hA, if_neg hi, if_pos rfl] at hce
        have h1 : (if h : 0 < i.val then A i ⟨i.val - 1, by omega⟩ * Y ⟨i.val - 1, by omega⟩ loop else 0) = 0 := by
          split_ifs with h; · rw [hodd_all ⟨i.val - 1, by omega⟩ loop (by dsimp; omega), mul_zero]
          · rfl
        have h2 : (if h : i.val + 1 < n then A i ⟨i.val + 1, h⟩ * Y ⟨i.val + 1, h⟩ loop else 0) = 0 := by
          split_ifs with h; · rw [hodd_all ⟨i.val + 1, h⟩ loop (by dsimp; omega), mul_zero]
          · rfl
        have h3 : (if h : 0 < loop.val then Y i ⟨loop.val - 1, by omega⟩ * A ⟨loop.val - 1, by omega⟩ loop else 0) = 0 := by
          split_ifs with h; · rw [hodd_all i ⟨loop.val - 1, by omega⟩ (by dsimp; omega), zero_mul]
          · rfl
        have h4 : (if h : loop.val + 1 < n then Y i ⟨loop.val + 1, h⟩ * A ⟨loop.val + 1, h⟩ loop else 0) = 0 := by
          split_ifs with h; · rw [hodd_all i ⟨loop.val + 1, h⟩ (by dsimp; omega), zero_mul]
          · rfl
        rw [h1, h2, h3, h4] at hce
        have hmul0 : Y i loop * A loop loop = 0 := by linarith
        have hne : A loop loop ≠ 0 := NSSP6172.realizes_ne_zero hA (Or.inr (Or.inr ⟨rfl, rfl⟩))
        exact (mul_eq_zero.mp hmul0).resolve_right hne
  -- Step 3: Cross-blocks of Y vanish
  have hY_LR := hcrossLR Y hYrow hYcol (fun i j _ _ => NSSP6172.comm_entry hcomm i j)
  have hY_RL := hcrossRL Y hYrow hYcol (fun i j _ _ => NSSP6172.comm_entry hcomm i j)
  -- Step 4: Y_{LL} = 0 by strong downward induction from loop - 1 to 0
  have hY_LL : ∀ d : ℕ, ∀ i j : Fin n, i.val < loop.val → j.val < loop.val →
      loop.val - 1 - i.val = d → Y i j = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih_all =>
    cases d with
    | zero =>
      intro i j hi hj hd
      have hce := NSSP6172.comm_entry hcomm loop j
      rw [NSSP6172.mul_apply_eq hA, NSSP6172.mul_right_apply_eq hA] at hce
      have hl_pos : 0 < loop.val := by omega
      have h_pred : (⟨loop.val - 1, by omega⟩ : Fin n) = i := by ext; simp; omega
      have hL3 : (if h : loop.val + 1 < n then A loop ⟨loop.val + 1, h⟩ * Y ⟨loop.val + 1, h⟩ j else 0) = 0 := by
        split_ifs with h; · rw [hY_RL ⟨loop.val + 1, h⟩ j (by dsimp; omega) hj, mul_zero]
        · rfl
      have hR1 : (if h : 0 < j.val then Y loop ⟨j.val - 1, by omega⟩ * A ⟨j.val - 1, by omega⟩ j else 0) = 0 := by
        split_ifs with h; · rw [hYrow, zero_mul]
        · rfl
      have hR2 : (if j = loop then Y loop j * A j j else 0) = 0 := by
        split_ifs; · rw [hYrow, zero_mul]
        · rfl
      have hR3 : (if h : j.val + 1 < n then Y loop ⟨j.val + 1, h⟩ * A ⟨j.val + 1, h⟩ j else 0) = 0 := by
        split_ifs with h; · rw [hYrow, zero_mul]
        · rfl
      rw [hR1, hR2, hR3, dif_pos hl_pos, if_pos rfl, h_pred, hYrow j, hL3] at hce
      have hmul0 : A loop i * Y i j = 0 := by linarith
      have hne : A loop i ≠ 0 := NSSP6172.realizes_ne_zero hA (Or.inr (Or.inl (by omega)))
      exact (mul_eq_zero.mp hmul0).resolve_left hne
    | succ d =>
      have ih : ∀ i j : Fin n, i.val < loop.val → j.val < loop.val →
          loop.val - 1 - i.val = d → Y i j = 0 := ih_all d (Nat.lt_succ_self d)
      intro i j hi hj hd
      let i1 : Fin n := ⟨i.val + 1, by omega⟩
      have hce := NSSP6172.comm_entry hcomm i1 j
      rw [NSSP6172.mul_apply_eq hA, NSSP6172.mul_right_apply_eq hA] at hce
      have hi1_pos : 0 < i1.val := by dsimp [i1]; omega
      have hi1_ne : i1 ≠ loop := by intro h; have := congr_arg Fin.val h; dsimp [i1] at this; omega
      have hi1_lt : i1.val + 1 < n := by dsimp [i1]; omega
      have h_pred : (⟨i1.val - 1, by omega⟩ : Fin n) = i := by ext; simp [i1]
      have hL3 : Y ⟨i1.val + 1, hi1_lt⟩ j = 0 := by
        by_cases htop : i1.val + 1 = loop.val
        · have heq : (⟨i1.val + 1, hi1_lt⟩ : Fin n) = loop := by ext; exact htop
          rw [heq]; exact hYrow j
        · have hi1v : i1.val = i.val + 1 := rfl
          exact ih_all (loop.val - 1 - (i1.val + 1)) (by omega)
            ⟨i1.val + 1, hi1_lt⟩ j (by dsimp; omega) hj rfl
      have hR1 : (if h : 0 < j.val then Y i1 ⟨j.val - 1, by omega⟩ * A ⟨j.val - 1, by omega⟩ j else 0) = 0 := by
        split_ifs with h
        · rw [ih i1 ⟨j.val - 1, by omega⟩ (by dsimp [i1]; omega) (by dsimp; omega) (by dsimp [i1]; omega), zero_mul]
        · rfl
      have hR2 : (if j = loop then Y i1 j * A j j else 0) = 0 := by
        split_ifs with h; · rw [h, hYcol, zero_mul]
        · rfl
      have hR3 : (if h : j.val + 1 < n then Y i1 ⟨j.val + 1, h⟩ * A ⟨j.val + 1, h⟩ j else 0) = 0 := by
        split_ifs with h
        · by_cases hjm : j.val + 1 = loop.val
          · have heq : (⟨j.val + 1, h⟩ : Fin n) = loop := by ext; exact hjm
            rw [heq, hYcol, zero_mul]
          · rw [ih i1 ⟨j.val + 1, h⟩ (by dsimp [i1]; omega) (by dsimp; omega) (by dsimp [i1]; omega), zero_mul]
        · rfl
      rw [dif_pos hi1_pos, if_neg hi1_ne, dif_pos hi1_lt, h_pred, hL3, hR1, hR2, hR3] at hce
      have hmul0 : A i1 i * Y i j = 0 := by linarith
      have hne : A i1 i ≠ 0 := NSSP6172.realizes_ne_zero hA (Or.inr (Or.inl rfl))
      exact (mul_eq_zero.mp hmul0).resolve_left hne
  -- Step 5: Y_{RR} = 0 by strong upward induction from loop + 1 to n - 1
  have hY_RR : ∀ d : ℕ, ∀ i j : Fin n, loop.val < i.val → loop.val < j.val →
      i.val - (loop.val + 1) = d → Y i j = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih_all =>
    cases d with
    | zero =>
      intro i j hi hj hd
      have hce := NSSP6172.comm_entry hcomm loop j
      rw [NSSP6172.mul_apply_eq hA, NSSP6172.mul_right_apply_eq hA] at hce
      have hl_lt : loop.val + 1 < n := by omega
      have h_succ : (⟨loop.val + 1, hl_lt⟩ : Fin n) = i := by ext; simp; omega
      have hL1 : (if h : 0 < loop.val then A loop ⟨loop.val - 1, by omega⟩ * Y ⟨loop.val - 1, by omega⟩ j else 0) = 0 := by
        split_ifs with h; · rw [hY_LR ⟨loop.val - 1, by omega⟩ j (by dsimp; omega) hj, mul_zero]
        · rfl
      have hR1 : (if h : 0 < j.val then Y loop ⟨j.val - 1, by omega⟩ * A ⟨j.val - 1, by omega⟩ j else 0) = 0 := by
        split_ifs with h; · rw [hYrow, zero_mul]
        · rfl
      have hR2 : (if j = loop then Y loop j * A j j else 0) = 0 := by
        split_ifs; · rw [hYrow, zero_mul]
        · rfl
      have hR3 : (if h : j.val + 1 < n then Y loop ⟨j.val + 1, h⟩ * A ⟨j.val + 1, h⟩ j else 0) = 0 := by
        split_ifs with h; · rw [hYrow, zero_mul]
        · rfl
      rw [hR1, hR2, hR3, hL1, if_pos rfl, dif_pos hl_lt, h_succ, hYrow j] at hce
      have hmul0 : A loop i * Y i j = 0 := by linarith
      have hne : A loop i ≠ 0 := NSSP6172.realizes_ne_zero hA (Or.inl (by omega))
      exact (mul_eq_zero.mp hmul0).resolve_left hne
    | succ d =>
      have ih : ∀ i j : Fin n, loop.val < i.val → loop.val < j.val →
          i.val - (loop.val + 1) = d → Y i j = 0 := ih_all d (Nat.lt_succ_self d)
      intro i j hi hj hd
      let i0 : Fin n := ⟨i.val - 1, by omega⟩
      have hce := NSSP6172.comm_entry hcomm i0 j
      rw [NSSP6172.mul_apply_eq hA, NSSP6172.mul_right_apply_eq hA] at hce
      have hi0_pos : 0 < i0.val := by dsimp [i0]; omega
      have hi0_ne : i0 ≠ loop := by intro h; have := congr_arg Fin.val h; dsimp [i0] at this; omega
      have hi0_lt : i0.val + 1 < n := by dsimp [i0]; omega
      have h_succ : (⟨i0.val + 1, hi0_lt⟩ : Fin n) = i := by ext; dsimp [i0]; omega
      have hL1 : Y ⟨i0.val - 1, by omega⟩ j = 0 := by
        by_cases hbot : i0.val - 1 = loop.val
        · have heq : (⟨i0.val - 1, by omega⟩ : Fin n) = loop := by ext; exact hbot
          rw [heq]; exact hYrow j
        · have hi0v : i0.val = i.val - 1 := rfl
          exact ih_all (i0.val - 1 - (loop.val + 1)) (by omega)
            ⟨i0.val - 1, by omega⟩ j (by dsimp; omega) hj rfl
      have hR1 : (if h : 0 < j.val then Y i0 ⟨j.val - 1, by omega⟩ * A ⟨j.val - 1, by omega⟩ j else 0) = 0 := by
        split_ifs with h
        · by_cases hjm : j.val - 1 = loop.val
          · have heq : (⟨j.val - 1, by omega⟩ : Fin n) = loop := by ext; exact hjm
            rw [heq, hYcol, zero_mul]
          · rw [ih i0 ⟨j.val - 1, by omega⟩ (by dsimp [i0]; omega) (by dsimp; omega) (by dsimp [i0]; omega), zero_mul]
        · rfl
      have hR2 : (if j = loop then Y i0 j * A j j else 0) = 0 := by
        split_ifs with h; · rw [h, hYcol, zero_mul]
        · rfl
      have hR3 : (if h : j.val + 1 < n then Y i0 ⟨j.val + 1, h⟩ * A ⟨j.val + 1, h⟩ j else 0) = 0 := by
        split_ifs with h
        · rw [ih i0 ⟨j.val + 1, h⟩ (by dsimp [i0]; omega) (by dsimp; omega) (by dsimp [i0]; omega), zero_mul]
        · rfl
      rw [dif_pos hi0_pos, if_neg hi0_ne, dif_pos hi0_lt, h_succ, hL1, hR1, hR2, hR3] at hce
      have hmul0 : A i0 i * Y i j = 0 := by linarith
      have hne : A i0 i ≠ 0 := NSSP6172.realizes_ne_zero hA (Or.inl (by dsimp [i0]; omega))
      exact (mul_eq_zero.mp hmul0).resolve_left hne
  ext i j
  have hYji : Y j i = 0 := by
    by_cases hj : j.val < loop.val
    · by_cases hi : i.val < loop.val
      · exact hY_LL (loop.val - 1 - j.val) j i hj hi rfl
      · by_cases him : i.val = loop.val
        · have heq : i = loop := by ext; exact him
          rw [heq]; exact hYcol j
        · exact hY_LR j i hj (by omega)
    · by_cases hjm : j.val = loop.val
      · have heq : j = loop := by ext; exact hjm
        rw [heq]; exact hYrow i
      · by_cases hi : i.val < loop.val
        · exact hY_RL j i (by omega) hi
        · by_cases him : i.val = loop.val
          · have heq : i = loop := by ext; exact him
            rw [heq]; exact hYcol j
          · exact hY_RR (j.val - (loop.val + 1)) j i (by omega) (by omega) rfl
  simpa [Y, Matrix.transpose_apply] using hYji

private lemma NSSP6172.allows_of_even_or_odd {n : ℕ} (loop : Fin n)
    (h : Even n ∨ Odd (loop.val + 1)) :
    singleLoopDoublePath_Allows loop := by
  by_cases hl : Even loop.val
  · exact NSSP6172.allows_of_even_loop loop hl
  · have hodd_l : loop.val % 2 = 1 := by
      rw [Nat.even_iff] at hl; omega
    have heven_n : Even n := by
      rcases h with hn | hk
      · exact hn
      · rcases hk with ⟨t, ht⟩; omega
    have hrev_even : Even loop.rev.val := by
      rw [Fin.val_rev, Nat.even_iff]
      rcases heven_n with ⟨t, ht⟩
      omega
    exact (NSSP6172.allows_rev loop).mp (NSSP6172.allows_of_even_loop loop.rev hrev_even)

-- Part 4: Not Requires when 3 <= k and k + 2 <= n
private noncomputable def NSSP6172.aRec : ℕ → ℝ
  | 0 => 1 / 2
  | i + 1 => 1 / 2 - NSSP6172.aRec i / 4

private lemma NSSP6172.aRec_bounds (i : ℕ) :
    0 < NSSP6172.aRec i ∧ NSSP6172.aRec i ≤ 1 / 2 := by
  induction i with
  | zero => constructor <;> norm_num [NSSP6172.aRec]
  | succ i ih =>
    rcases ih with ⟨h1, h2⟩
    constructor <;> dsimp [NSSP6172.aRec] <;> linarith

private noncomputable def NSSP6172.blockWeight (m : ℕ) (i : ℕ) : ℝ :=
  if m = 2 then 1
  else if i + 2 < m then NSSP6172.aRec i
  else Real.sqrt (1 - NSSP6172.aRec (m - 3) / 2)

private lemma NSSP6172.blockWeight_pos (m : ℕ) (i : ℕ) :
    0 < NSSP6172.blockWeight m i := by
  unfold NSSP6172.blockWeight
  split_ifs
  · norm_num
  · exact (NSSP6172.aRec_bounds i).1
  · apply Real.sqrt_pos.mpr
    have := (NSSP6172.aRec_bounds (m - 3)).2
    linarith

private noncomputable def NSSP6172.blockVec (m : ℕ) (i : ℕ) : ℝ :=
  if m = 2 then 1
  else if i + 1 < m then (2 : ℝ) ^ i
  else NSSP6172.blockWeight m (m - 2) * (2 : ℝ) ^ (m - 2)

private lemma NSSP6172.blockVec_pos (m : ℕ) (i : ℕ) :
    0 < NSSP6172.blockVec m i := by
  unfold NSSP6172.blockVec
  split_ifs
  · norm_num
  · positivity
  · exact mul_pos (NSSP6172.blockWeight_pos m (m - 2)) (by positivity)

private lemma NSSP6172.block_eigen {m : ℕ} (hm : 2 ≤ m) (i : ℕ) (hi : i < m) :
    (if 0 < i then NSSP6172.blockWeight m (i - 1) * NSSP6172.blockVec m (i - 1) else 0) +
    (if i + 1 < m then NSSP6172.blockWeight m i * NSSP6172.blockVec m (i + 1) else 0) =
    NSSP6172.blockVec m i := by
  by_cases hm2 : m = 2
  · subst hm2
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> simp [NSSP6172.blockWeight, NSSP6172.blockVec]
  · by_cases hi0 : i = 0
    · subst hi0
      have h1 : (0 : ℕ) + 1 < m := by omega
      have h2 : (0 : ℕ) + 2 < m := by omega
      simp [NSSP6172.blockWeight, NSSP6172.blockVec, hm2, h1, h2, NSSP6172.aRec]
    · by_cases hi_mid : i + 2 < m
      · have h0 : 0 < i := by omega
        have h1 : i + 1 < m := by omega
        have hprev : i - 1 + 2 < m := by omega
        have hprev1 : i - 1 + 1 < m := by omega
        have hnext1 : i + 1 + 1 < m := by omega
        simp only [h0, h1, ite_true, NSSP6172.blockWeight, NSSP6172.blockVec,
          hm2, hi_mid, hprev, hprev1, hnext1, ite_false]
        obtain ⟨k, hk⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
        have hsub : i - 1 = k := by omega
        have hrec : NSSP6172.aRec i = 1 / 2 - NSSP6172.aRec (i - 1) / 4 := by
          rw [hsub, hk]; rfl
        have hp1 : (2 : ℝ) ^ i = 2 * (2 : ℝ) ^ (i - 1) := by
          rw [hsub, hk, pow_succ]; ring
        have hp2 : (2 : ℝ) ^ (i + 1) = 4 * (2 : ℝ) ^ (i - 1) := by
          rw [pow_succ, hp1]; ring
        rw [hrec, hp1, hp2]; ring
      · by_cases hi_pen : i + 1 < m
        · have hi_eq : i = m - 2 := by omega
          have h0 : 0 < i := by omega
          have hprev : i - 1 + 2 < m := by omega
          have hprev1 : i - 1 + 1 < m := by omega
          have hnext1 : ¬ (i + 1 + 1 < m) := by omega
          simp only [h0, hi_pen, ite_true, NSSP6172.blockWeight, NSSP6172.blockVec,
            hm2, hi_mid, hprev, hprev1, hnext1, ite_false]
          have hsub : i - 1 = m - 3 := by omega
          have hsq : Real.sqrt (1 - NSSP6172.aRec (m - 3) / 2) *
              Real.sqrt (1 - NSSP6172.aRec (m - 3) / 2) = 1 - NSSP6172.aRec (m - 3) / 2 := by
            apply Real.mul_self_sqrt
            have := (NSSP6172.aRec_bounds (m - 3)).2
            linarith
          have hp : (2 : ℝ) ^ (m - 2) = 2 * (2 : ℝ) ^ (m - 3) := by
            have : m - 2 = (m - 3) + 1 := by omega
            rw [this, pow_succ]; ring
          rw [hsub, hi_eq]
          have hnot2 : ¬ (m - 2 + 2 < m) := by omega
          rw [if_neg hnot2]
          have hsq' : Real.sqrt (1 - NSSP6172.aRec (m - 3) / 2) *
              (Real.sqrt (1 - NSSP6172.aRec (m - 3) / 2) * (2 : ℝ) ^ (m - 2)) =
              (1 - NSSP6172.aRec (m - 3) / 2) * (2 : ℝ) ^ (m - 2) := by
            rw [← mul_assoc, hsq]
          rw [hsq', hp]; ring
        · have hi_eq : i = m - 1 := by omega
          have h0 : 0 < i := by omega
          have hprev1 : i - 1 + 1 < m := by omega
          have hsub : i - 1 = m - 2 := by omega
          rw [if_pos h0, if_neg hi_pen, add_zero]
          unfold NSSP6172.blockVec
          rw [if_neg hm2, if_neg hm2, if_pos hprev1, if_neg hi_pen, hsub]

private lemma NSSP6172.not_requires_of_interior {n : ℕ} (loop : Fin n)
    (hL : 2 ≤ loop.val) (hR : loop.val + 2 < n) :
    ¬ singleLoopDoublePath_Requires loop := by
  intro hReq
  have hmL : 2 ≤ loop.val := hL
  have hmR : 2 ≤ n - 1 - loop.val := by omega
  let edgeW : ℕ → ℝ := fun i =>
    if i + 1 < loop.val then NSSP6172.blockWeight loop.val i
    else if i + 1 = loop.val then 1
    else if i = loop.val then 1
    else NSSP6172.blockWeight (n - 1 - loop.val) (n - 2 - i)
  have hedge_pos : ∀ i : ℕ, 0 < edgeW i := by
    intro i
    dsimp [edgeW]
    split_ifs
    · exact NSSP6172.blockWeight_pos loop.val i
    · norm_num
    · norm_num
    · exact NSSP6172.blockWeight_pos (n - 1 - loop.val) (n - 2 - i)
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    if i.val + 1 = j.val then edgeW i.val
    else if j.val + 1 = i.val then edgeW j.val
    else if i = loop ∧ j = loop then 1
    else 0
  have hA : singleLoopDoublePath_Realizes loop A := by
    intro i j
    simp only [A, Matrix.of_apply, singleLoopDoublePath_arc]
    by_cases h1 : i.val + 1 = j.val
    · simp [h1, (hedge_pos i.val).ne']
    · by_cases h2 : j.val + 1 = i.val
      · simp [h1, h2, (hedge_pos j.val).ne']
      · by_cases h3 : i = loop ∧ j = loop
        · simp [h1, h2, h3]
        · simp [h1, h2, h3]
  let cScale : ℝ := -(NSSP6172.blockVec loop.val (loop.val - 1) /
      NSSP6172.blockVec (n - 1 - loop.val) (n - 1 - loop.val - 1))
  let v : Fin n → ℝ := fun i =>
    if i.val < loop.val then NSSP6172.blockVec loop.val i.val
    else if i.val = loop.val then 0
    else cScale * NSSP6172.blockVec (n - 1 - loop.val) (n - 1 - i.val)
  have hAv : ∀ i : Fin n, ∑ j : Fin n, A i j * v j = v i := by
    intro i
    have hmul := NSSP6172.mul_apply_eq hA (Y := Matrix.of fun r _ => v r) i i
    simp only [Matrix.mul_apply, Matrix.of_apply] at hmul
    rw [hmul]
    by_cases hiL : i.val < loop.val
    · have hi_ne : i ≠ loop := by intro h; subst h; omega
      have hi_lt : i.val + 1 < n := by omega
      rw [if_neg hi_ne, dif_pos hi_lt]
      have ht1 : (if h : 0 < i.val then A i ⟨i.val - 1, by omega⟩ * v ⟨i.val - 1, by omega⟩ else 0) =
          if 0 < i.val then NSSP6172.blockWeight loop.val (i.val - 1) * NSSP6172.blockVec loop.val (i.val - 1) else 0 := by
        by_cases h0 : 0 < i.val
        · rw [dif_pos h0, if_pos h0]
          have hA1 : A i ⟨i.val - 1, by omega⟩ = NSSP6172.blockWeight loop.val (i.val - 1) := by
            simp only [A, Matrix.of_apply, edgeW]
            rw [if_neg (by omega), if_pos (by omega), if_pos (by omega)]
          have hv1 : v ⟨i.val - 1, by omega⟩ = NSSP6172.blockVec loop.val (i.val - 1) := by
            dsimp [v]; rw [if_pos (by omega)]
          rw [hA1, hv1]
        · rw [dif_neg h0, if_neg h0]
      have ht2 : A i ⟨i.val + 1, hi_lt⟩ * v ⟨i.val + 1, hi_lt⟩ =
          if i.val + 1 < loop.val then NSSP6172.blockWeight loop.val i.val * NSSP6172.blockVec loop.val (i.val + 1) else 0 := by
        by_cases h1 : i.val + 1 < loop.val
        · rw [if_pos h1]
          have hA2 : A i ⟨i.val + 1, hi_lt⟩ = NSSP6172.blockWeight loop.val i.val := by
            simp [A, edgeW, h1]
          have hv2 : v ⟨i.val + 1, hi_lt⟩ = NSSP6172.blockVec loop.val (i.val + 1) := by
            dsimp [v]; rw [if_pos h1]
          rw [hA2, hv2]
        · rw [if_neg h1]
          have hv2 : v ⟨i.val + 1, hi_lt⟩ = 0 := by
            dsimp [v]; rw [if_neg h1, if_pos (by omega)]
          rw [hv2, mul_zero]
      rw [ht1, ht2, add_zero]
      have hvi : v i = NSSP6172.blockVec loop.val i.val := by dsimp [v]; rw [if_pos hiL]
      rw [hvi]
      exact NSSP6172.block_eigen hmL i.val hiL
    · by_cases hiM : i.val = loop.val
      · have hi_eq : i = loop := by ext; exact hiM
        have h0 : 0 < i.val := by omega
        have hlt : i.val + 1 < n := by omega
        rw [dif_pos h0, if_pos hi_eq, dif_pos hlt]
        have hvM : v i = 0 := by dsimp [v]; rw [if_neg hiL, if_pos hiM]
        have hA1 : A i ⟨i.val - 1, by omega⟩ = 1 := by
          simp only [A, Matrix.of_apply, edgeW]
          rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]
        have hA2 : A i ⟨i.val + 1, hlt⟩ = 1 := by
          simp only [A, Matrix.of_apply, edgeW, ite_true]
          rw [if_neg (by omega), if_neg (by omega), if_pos hiM]
        have hv1 : v ⟨i.val - 1, by omega⟩ = NSSP6172.blockVec loop.val (loop.val - 1) := by
          dsimp [v]; rw [if_pos (by omega), hiM]
        have hv2 : v ⟨i.val + 1, hlt⟩ = cScale * NSSP6172.blockVec (n - 1 - loop.val) (n - 1 - loop.val - 1) := by
          dsimp [v]
          rw [if_neg (by omega), if_neg (by omega)]
          congr 2; omega
        rw [hvM, hA1, hA2, hv1, hv2]
        have hpos := (NSSP6172.blockVec_pos (n - 1 - loop.val) (n - 1 - loop.val - 1)).ne'
        dsimp [cScale]
        field_simp [hpos]
        ring
      · have hiR : loop.val < i.val := by omega
        have hi_ne : i ≠ loop := by intro h; subst h; omega
        have h0 : 0 < i.val := by omega
        rw [dif_pos h0, if_neg hi_ne, add_zero]
        have hp : n - 1 - i.val < n - 1 - loop.val := by omega
        have ht1 : A i ⟨i.val - 1, by omega⟩ * v ⟨i.val - 1, by omega⟩ =
            cScale * (if (n - 1 - i.val) + 1 < n - 1 - loop.val then
              NSSP6172.blockWeight (n - 1 - loop.val) (n - 1 - i.val) *
              NSSP6172.blockVec (n - 1 - loop.val) ((n - 1 - i.val) + 1) else 0) := by
          by_cases h1 : (n - 1 - i.val) + 1 < n - 1 - loop.val
          · rw [if_pos h1]
            have hA1 : A i ⟨i.val - 1, by omega⟩ = NSSP6172.blockWeight (n - 1 - loop.val) (n - 1 - i.val) := by
              simp only [A, Matrix.of_apply, edgeW]
              rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
              congr 1; omega
            have hv1 : v ⟨i.val - 1, by omega⟩ = cScale * NSSP6172.blockVec (n - 1 - loop.val) ((n - 1 - i.val) + 1) := by
              dsimp [v]; rw [if_neg (by omega), if_neg (by omega)]; congr 2; omega
            rw [hA1, hv1]; ring
          · rw [if_neg h1]
            have hv1 : v ⟨i.val - 1, by omega⟩ = 0 := by
              dsimp [v]; rw [if_neg (by omega), if_pos (by omega)]
            rw [hv1, mul_zero, mul_zero]
        have ht2 : (if h : i.val + 1 < n then A i ⟨i.val + 1, h⟩ * v ⟨i.val + 1, h⟩ else 0) =
            cScale * (if 0 < n - 1 - i.val then
              NSSP6172.blockWeight (n - 1 - loop.val) ((n - 1 - i.val) - 1) *
              NSSP6172.blockVec (n - 1 - loop.val) ((n - 1 - i.val) - 1) else 0) := by
          by_cases h1 : 0 < n - 1 - i.val
          · have hlt : i.val + 1 < n := by omega
            rw [dif_pos hlt, if_pos h1]
            have hA2 : A i ⟨i.val + 1, hlt⟩ = NSSP6172.blockWeight (n - 1 - loop.val) ((n - 1 - i.val) - 1) := by
              simp only [A, Matrix.of_apply, edgeW, ite_true]
              rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
              congr 1; omega
            have hv2 : v ⟨i.val + 1, hlt⟩ = cScale * NSSP6172.blockVec (n - 1 - loop.val) ((n - 1 - i.val) - 1) := by
              dsimp [v]; rw [if_neg (by omega), if_neg (by omega)]; congr 2
            rw [hA2, hv2]; ring
          · have hlt : ¬ (i.val + 1 < n) := by omega
            rw [dif_neg hlt, if_neg h1, mul_zero]
        rw [ht1, ht2]
        have heig := NSSP6172.block_eigen hmR (n - 1 - i.val) hp
        have hvi : v i = cScale * NSSP6172.blockVec (n - 1 - loop.val) (n - 1 - i.val) := by
          dsimp [v]; rw [if_neg hiL, if_neg hiM]
        rw [hvi]
        have heig' : cScale * ((if 0 < n - 1 - i.val then
              NSSP6172.blockWeight (n - 1 - loop.val) ((n - 1 - i.val) - 1) *
              NSSP6172.blockVec (n - 1 - loop.val) ((n - 1 - i.val) - 1) else 0) +
            (if (n - 1 - i.val) + 1 < n - 1 - loop.val then
              NSSP6172.blockWeight (n - 1 - loop.val) (n - 1 - i.val) *
              NSSP6172.blockVec (n - 1 - loop.val) ((n - 1 - i.val) + 1) else 0)) =
            cScale * NSSP6172.blockVec (n - 1 - loop.val) (n - 1 - i.val) := by
          rw [heig]
        linarith
  let X : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    if (i.val + j.val) % 2 = 0 then v i * v j else 0
  have hAX : ∀ i j, A i j * X i j = 0 := by
    intro i j
    by_cases harc : singleLoopDoublePath_arc loop i j
    · rcases harc with h1 | h2 | ⟨hi, hj⟩
      · have : (i.val + j.val) % 2 ≠ 0 := by omega
        simp [X, this]
      · have : (i.val + j.val) % 2 ≠ 0 := by omega
        simp [X, this]
      · rw [hi, hj]
        have hvM : v loop = 0 := by dsimp [v]; rw [if_neg (lt_irrefl _), if_pos rfl]
        simp [X, hvM]
    · rw [NSSP6172.realizes_eq_zero hA harc, zero_mul]
  have hAsym : A.transpose = A := by
    ext i j
    simp only [Matrix.transpose_apply, A, Matrix.of_apply]
    by_cases h1 : i.val + 1 = j.val
    · have h2 : ¬ (j.val + 1 = i.val) := by omega
      simp [h1, h2]
    · by_cases h2 : j.val + 1 = i.val
      · simp [h1, h2]
      · by_cases h3 : i = loop ∧ j = loop
        · simp [h1, h2, h3]
        · have h3' : ¬ (j = loop ∧ i = loop) := by tauto
          simp [h1, h2, h3, h3']
  have hAv_alt : ∀ i : Fin n, ∑ j : Fin n, A i j * ((-1 : ℝ) ^ j.val * v j) =
      -((-1 : ℝ) ^ i.val * v i) := by
    intro i
    have hmul := NSSP6172.mul_apply_eq hA (Y := Matrix.of fun r _ => (-1 : ℝ) ^ r.val * v r) i i
    have hmul2 := NSSP6172.mul_apply_eq hA (Y := Matrix.of fun r _ => v r) i i
    simp only [Matrix.mul_apply, Matrix.of_apply] at hmul hmul2
    rw [hmul]
    have hAv_i := hAv i
    rw [hmul2] at hAv_i
    have hmid : (if i = loop then A i i * ((-1 : ℝ) ^ i.val * v i) else 0) = 0 := by
      split_ifs with h
      · rw [h]; have hvM : v loop = 0 := by dsimp [v]; rw [if_neg (lt_irrefl _), if_pos rfl]
        simp [hvM]
      · rfl
    have hmid2 : (if i = loop then A i i * v i else 0) = 0 := by
      split_ifs with h
      · rw [h]; have hvM : v loop = 0 := by dsimp [v]; rw [if_neg (lt_irrefl _), if_pos rfl]
        simp [hvM]
      · rfl
    rw [hmid]; rw [hmid2] at hAv_i
    have ht1 : (if h : 0 < i.val then A i ⟨i.val - 1, by omega⟩ * ((-1 : ℝ) ^ (i.val - 1) * v ⟨i.val - 1, by omega⟩) else 0) =
        -((-1 : ℝ) ^ i.val * (if h : 0 < i.val then A i ⟨i.val - 1, by omega⟩ * v ⟨i.val - 1, by omega⟩ else 0)) := by
      split_ifs with h
      · have hpow : (-1 : ℝ) ^ i.val = -((-1 : ℝ) ^ (i.val - 1)) := by
          obtain ⟨k, hk⟩ : ∃ k, i.val = k + 1 := ⟨i.val - 1, by omega⟩
          have hsub : i.val - 1 = k := by omega
          rw [hsub, hk, pow_succ]; ring
        rw [hpow]; ring
      · ring
    have ht2 : (if h : i.val + 1 < n then A i ⟨i.val + 1, h⟩ * ((-1 : ℝ) ^ (i.val + 1) * v ⟨i.val + 1, h⟩) else 0) =
        -((-1 : ℝ) ^ i.val * (if h : i.val + 1 < n then A i ⟨i.val + 1, h⟩ * v ⟨i.val + 1, h⟩ else 0)) := by
      split_ifs with h
      · rw [pow_succ]; ring
      · ring
    rw [ht1, ht2]
    have hsc : -((-1 : ℝ) ^ i.val * ((if h : 0 < i.val then A i ⟨i.val - 1, by omega⟩ * v ⟨i.val - 1, by omega⟩ else 0) + 0 +
        (if h : i.val + 1 < n then A i ⟨i.val + 1, h⟩ * v ⟨i.val + 1, h⟩ else 0))) = -((-1 : ℝ) ^ i.val * v i) := by
      rw [hAv_i]
    linarith
  have hcomm : A * X.transpose - X.transpose * A = 0 := by
    have hXform : ∀ i j : Fin n, X.transpose i j =
        (v i * v j + ((-1 : ℝ) ^ i.val * v i) * ((-1 : ℝ) ^ j.val * v j)) / 2 := by
      intro i j
      simp only [Matrix.transpose_apply, X, Matrix.of_apply]
      have hpow : (-1 : ℝ) ^ i.val * (-1 : ℝ) ^ j.val = (-1 : ℝ) ^ (i.val + j.val) := by
        rw [pow_add]
      have hsign : ((-1 : ℝ) ^ i.val * v i) * ((-1 : ℝ) ^ j.val * v j) =
          (-1 : ℝ) ^ (i.val + j.val) * (v i * v j) := by
        rw [← hpow]; ring
      rw [hsign]
      by_cases hp : (i.val + j.val) % 2 = 0
      · have hev : Even (i.val + j.val) := Nat.even_iff.mpr hp
        rw [hev.neg_one_pow, if_pos (by omega)]; ring
      · have hod : Odd (i.val + j.val) := Nat.odd_iff.mpr (by omega)
        rw [hod.neg_one_pow, if_neg (by omega)]; ring
    ext i j
    simp only [Matrix.sub_apply, Matrix.zero_apply, Matrix.mul_apply, hXform]
    have hLHS : ∑ k : Fin n, A i k * ((v k * v j + ((-1 : ℝ) ^ k.val * v k) * ((-1 : ℝ) ^ j.val * v j)) / 2) =
        (v i * v j - ((-1 : ℝ) ^ i.val * v i) * ((-1 : ℝ) ^ j.val * v j)) / 2 := by
      have hsplit : ∀ k : Fin n,
          A i k * ((v k * v j + ((-1 : ℝ) ^ k.val * v k) * ((-1 : ℝ) ^ j.val * v j)) / 2) =
          (A i k * v k) * (v j / 2) + (A i k * ((-1 : ℝ) ^ k.val * v k)) * (((-1 : ℝ) ^ j.val * v j) / 2) := by
        intro k; ring
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, hAv i, hAv_alt i]
      ring
    have hRHS : ∑ k : Fin n, ((v i * v k + ((-1 : ℝ) ^ i.val * v i) * ((-1 : ℝ) ^ k.val * v k)) / 2) * A k j =
        (v i * v j - ((-1 : ℝ) ^ i.val * v i) * ((-1 : ℝ) ^ j.val * v j)) / 2 := by
      have hsplit : ∀ k : Fin n,
          ((v i * v k + ((-1 : ℝ) ^ i.val * v i) * ((-1 : ℝ) ^ k.val * v k)) / 2) * A k j =
          (A j k * v k) * (v i / 2) + (A j k * ((-1 : ℝ) ^ k.val * v k)) * (((-1 : ℝ) ^ i.val * v i) / 2) := by
        intro k
        have hAkj : A k j = A j k := by
          have := congr_fun (congr_fun hAsym j) k
          simpa [Matrix.transpose_apply] using this
        rw [hAkj]; ring
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, hAv j, hAv_alt j]
      ring
    rw [hLHS, hRHS, sub_self]
  have hX0 := hReq A hA X hAX hcomm
  have h00 := congr_fun (congr_fun hX0 ⟨0, by omega⟩) ⟨0, by omega⟩
  have hv0 : 0 < v ⟨0, by omega⟩ := by
    dsimp [v]; rw [if_pos (by omega)]; exact NSSP6172.blockVec_pos loop.val 0
  simp only [X, Matrix.of_apply, Matrix.zero_apply, add_zero, Nat.zero_mod, ite_true] at h00
  nlinarith

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn loop
  dsimp only
  have hAllows : singleLoopDoublePath_Allows loop ↔ Even n ∨ Odd (loop.val + 1) := by
    constructor
    · intro hA
      by_contra hnot
      have hodd : Odd n := by
        rw [not_or] at hnot
        exact Nat.not_even_iff_odd.mp hnot.1
      have heven : Even (loop.val + 1) := by
        rw [not_or] at hnot
        exact Nat.not_odd_iff_even.mp hnot.2
      exact NSSP6172.not_allows_of_odd_even hn loop hodd heven hA
    · exact NSSP6172.allows_of_even_or_odd loop
  have hRequires : singleLoopDoublePath_Requires loop ↔
      loop.val + 1 = 1 ∨ loop.val + 1 = n ∨ (Even n ∧ (loop.val + 1 = 2 ∨ loop.val + 1 + 1 = n)) := by
    constructor
    · intro hR
      by_contra hnot
      simp only [not_or, not_and] at hnot
      rcases hnot with ⟨h1, h2, h3⟩
      by_cases hL : 2 ≤ loop.val
      · by_cases hR' : loop.val + 2 < n
        · exact NSSP6172.not_requires_of_interior loop hL hR' hR
        · have hpen : loop.val + 1 + 1 = n := by omega
          have hodd_n : Odd n := by
            by_contra hev
            exact (h3 (Nat.not_odd_iff_even.mp hev)).2 hpen
          have hev_k : Even (loop.val + 1) := by
            rcases hodd_n with ⟨t, ht⟩
            exact ⟨t, by omega⟩
          have hA : singleLoopDoublePath_Allows loop :=
            ⟨NSSP6172.witnessA loop, NSSP6172.witnessA_realizes loop,
              hR (NSSP6172.witnessA loop) (NSSP6172.witnessA_realizes loop)⟩
          exact NSSP6172.not_allows_of_odd_even hn loop hodd_n hev_k hA
      · have hk2 : loop.val + 1 = 2 := by omega
        have hodd_n : Odd n := by
          by_contra hev
          exact (h3 (Nat.not_odd_iff_even.mp hev)).1 hk2
        have hev_k : Even (loop.val + 1) := ⟨1, by omega⟩
        have hA : singleLoopDoublePath_Allows loop :=
          ⟨NSSP6172.witnessA loop, NSSP6172.witnessA_realizes loop,
            hR (NSSP6172.witnessA loop) (NSSP6172.witnessA_realizes loop)⟩
        exact NSSP6172.not_allows_of_odd_even hn loop hodd_n hev_k hA
    · rintro (h1 | h2 | ⟨hev, h3 | h4⟩)
      · exact NSSP6172.requires_loop_zero loop (by omega)
      · exact (NSSP6172.requires_rev loop).mp
          (NSSP6172.requires_loop_zero loop.rev (by simp [Fin.val_rev]; omega))
      · exact NSSP6172.requires_even_loop_one loop hev (by omega)
      · exact (NSSP6172.requires_rev loop).mp
          (NSSP6172.requires_even_loop_one loop.rev hev (by simp [Fin.val_rev]; omega))
  refine ⟨hAllows, hRequires, ?_, ?_⟩
  · rw [hAllows, hRequires]
    constructor
    · rintro ⟨hA, hnotR⟩
      refine ⟨hA, ?_, ?_⟩
      · by_contra hlt
        have hk : loop.val + 1 = 1 ∨ loop.val + 1 = 2 := by omega
        rcases hk with h1 | h2
        · exact hnotR (Or.inl h1)
        · rcases hA with hev | hodd
          · exact hnotR (Or.inr (Or.inr ⟨hev, Or.inl h2⟩))
          · rcases hodd with ⟨t, ht⟩; omega
      · by_contra hgt
        have hk : loop.val + 1 = n ∨ loop.val + 1 + 1 = n := by omega
        rcases hk with h1 | h2
        · exact hnotR (Or.inr (Or.inl h1))
        · rcases hA with hev | hodd
          · exact hnotR (Or.inr (Or.inr ⟨hev, Or.inr h2⟩))
          · rcases hodd with ⟨t, ht⟩
            have hodd_n : Even n := ⟨t + 1, by omega⟩
            exact hnotR (Or.inr (Or.inr ⟨hodd_n, Or.inr h2⟩))
    · rintro ⟨hA, h3, h4⟩
      refine ⟨hA, ?_⟩
      rintro (h1 | h2 | ⟨_, h5 | h6⟩) <;> omega
  · rw [hAllows, not_or, Nat.not_even_iff_odd, Nat.not_odd_iff_even]
