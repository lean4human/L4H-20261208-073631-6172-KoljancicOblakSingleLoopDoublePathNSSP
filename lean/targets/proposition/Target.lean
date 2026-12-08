import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic

/-!
Sara Koljančić and Polona Oblak, arXiv:2604.21552v1, Problem 1.6(a)–(c)
restricted to the single-loop subproblem posed in §5, p. 22.
-/

/-- The two arcs between neighboring vertices and the loop at `loop`. -/
def singleLoopDoublePath_arc {n : ℕ} (loop i j : Fin n) : Prop :=
  i.val + 1 = j.val ∨ j.val + 1 = i.val ∨ (i = loop ∧ j = loop)

/-- The real matrices with exactly this zero–nonzero pattern. -/
def singleLoopDoublePath_Realizes {n : ℕ} (loop : Fin n) (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, A i j ≠ 0 ↔ singleLoopDoublePath_arc loop i j

/-- Definition 1.1 applied to an unrestricted real test matrix. -/
def singleLoopDoublePath_HasNSSP {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ X : Matrix (Fin n) (Fin n) ℝ,
    (∀ i j, A i j * X i j = 0) →
    A * X.transpose - X.transpose * A = 0 →
    X = 0

def singleLoopDoublePath_Requires {n : ℕ} (loop : Fin n) : Prop :=
  ∀ A, singleLoopDoublePath_Realizes loop A → singleLoopDoublePath_HasNSSP A

def singleLoopDoublePath_Allows {n : ℕ} (loop : Fin n) : Prop :=
  ∃ A, singleLoopDoublePath_Realizes loop A ∧ singleLoopDoublePath_HasNSSP A

/-- Allowance and the three classes in Problem 1.6, in terms of the
one-based loop position `k`. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 0 < n → ∀ loop : Fin n,
    let k := loop.val + 1
    (singleLoopDoublePath_Allows loop ↔ Even n ∨ Odd k) ∧
    (singleLoopDoublePath_Requires loop ↔ k = 1 ∨ k = n ∨ (Even n ∧ (k = 2 ∨ k + 1 = n))) ∧
    (singleLoopDoublePath_Allows loop ∧ ¬ singleLoopDoublePath_Requires loop ↔ (Even n ∨ Odd k) ∧ 3 ≤ k ∧ k + 2 ≤ n) ∧
    (¬ singleLoopDoublePath_Allows loop ↔ Odd n ∧ Even k)
