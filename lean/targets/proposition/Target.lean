import Mathlib

universe u

/-- An asymmetric norm with separation by the two directions together. -/
def AgyingiGaba87.IsAsymmetricNorm {X : Type u} [AddCommGroup X] [Module ℝ X]
    (p : X → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧
  (∀ x y, p (x + y) ≤ p x + p y) ∧
  (∀ (a : ℝ) (x : X), 0 ≤ a → p (a • x) = a * p x) ∧
  (∀ x, p x = 0 → p (-x) = 0 → x = 0)

/-- Equation (1) of the source for the directed distance d(x,y) = p(x-y). -/
def AgyingiGaba87.IsQHyperconvex {X : Type u} [AddCommGroup X] (p : X → ℝ) : Prop :=
  ∀ (I : Type u) (x : I → X) (r s : I → ℝ),
    (∀ i, 0 ≤ r i) → (∀ i, 0 ≤ s i) →
    (∀ i j, p (x i - x j) ≤ r i + s j) →
    ∃ z : X, ∀ i, p (x i - z) ≤ r i ∧ p (z - x i) ≤ s i

/-- Positive-part coordinate maximum, equal to zero in dimension zero. -/
noncomputable def AgyingiGaba87.coordinateNorm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  sSup (insert 0 (Set.range x))

def wishpool_target_prop : Prop :=
  ∀ (X : Type u) [AddCommGroup X] [Module ℝ X] (p : X → ℝ),
    AgyingiGaba87.IsAsymmetricNorm p → AgyingiGaba87.IsQHyperconvex p →
    ∃ (n : ℕ) (S : Submodule ℝ (Fin n → ℝ)),
      IsClosed (S : Set (Fin n → ℝ)) ∧
      ∃ e : X ≃ₗ[ℝ] S, ∀ x, p x = AgyingiGaba87.coordinateNorm (e x : Fin n → ℝ)
