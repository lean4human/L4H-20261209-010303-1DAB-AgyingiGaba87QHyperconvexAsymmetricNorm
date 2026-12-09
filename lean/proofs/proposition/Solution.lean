-- trureturing-ref: 319003fd4fb142c40fd66dcc33ac1295944461b1
import Target

open scoped ENNReal

universe u

open AgyingiGaba87

private abbrev BoundedSequences := lp (fun _ : ULift.{u} ℕ => ℝ) ∞

private noncomputable def positiveSup (x : BoundedSequences.{u}) : ℝ :=
  sSup (insert 0 (Set.range fun i => x i))

private theorem coordinateSet_bddAbove (x : BoundedSequences.{u}) :
    BddAbove (insert 0 (Set.range fun i => x i)) := by
  refine ⟨‖x‖, ?_⟩
  intro y hy
  rcases Set.mem_insert_iff.mp hy with rfl | ⟨i, rfl⟩
  · exact norm_nonneg x
  · exact (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero x i)

private theorem positiveSup_nonneg (x : BoundedSequences.{u}) : 0 ≤ positiveSup x :=
  le_csSup (coordinateSet_bddAbove x) (Set.mem_insert _ _)

private theorem le_positiveSup (x : BoundedSequences.{u}) (i : ULift.{u} ℕ) :
    x i ≤ positiveSup x :=
  le_csSup (coordinateSet_bddAbove x) (Set.mem_insert_of_mem _ (Set.mem_range_self i))

private theorem positiveSup_le {x : BoundedSequences.{u}} {b : ℝ}
    (hb : 0 ≤ b) (h : ∀ i, x i ≤ b) : positiveSup x ≤ b := by
  apply csSup_le ⟨0, Set.mem_insert _ _⟩
  intro y hy
  rcases Set.mem_insert_iff.mp hy with rfl | ⟨i, rfl⟩
  · exact hb
  · exact h i

private theorem positiveSup_isAsymmetricNorm :
    IsAsymmetricNorm (positiveSup.{u}) := by
  refine ⟨positiveSup_nonneg, ?_, ?_, ?_⟩
  · intro x y
    apply positiveSup_le (add_nonneg (positiveSup_nonneg x) (positiveSup_nonneg y))
    intro i
    simpa only [lp.coeFn_add, Pi.add_apply] using
      add_le_add (le_positiveSup x i) (le_positiveSup y i)
  · intro a x ha
    rcases eq_or_lt_of_le ha with rfl | ha
    · simp only [zero_smul, zero_mul]
      apply le_antisymm _ (positiveSup_nonneg _)
      exact positiveSup_le le_rfl (fun i => by simp)
    · apply le_antisymm
      · apply positiveSup_le (mul_nonneg ha.le (positiveSup_nonneg x))
        intro i
        simpa only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] using
          mul_le_mul_of_nonneg_left (le_positiveSup x i) ha.le
      · rw [mul_comm a]
        apply (le_div_iff₀ ha).mp
        apply positiveSup_le (div_nonneg (positiveSup_nonneg _) ha.le)
        intro i
        apply (le_div_iff₀ ha).mpr
        simpa only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_comm] using
          le_positiveSup (a • x) i
  · intro x hx hneg
    apply lp.ext
    funext i
    have h₁ := (le_positiveSup x i).trans_eq hx
    have h₂ := (le_positiveSup (-x) i).trans_eq hneg
    simp only [lp.coeFn_neg, Pi.neg_apply] at h₂
    simp only [lp.coeFn_zero, Pi.zero_apply]
    linarith

private theorem positiveSup_isQHyperconvex :
    IsQHyperconvex (positiveSup.{u}) := by
  intro I x r s hr hs h
  cases isEmpty_or_nonempty I with
  | inl hempty =>
    exact ⟨0, fun i => (hempty.false i).elim⟩
  | inr hnonempty =>
    let i₀ := hnonempty.some
    have compatible (i j : I) (k : ULift.{u} ℕ) :
        x i k - r i ≤ x j k + s j := by
      have hcoord := (le_positiveSup (x i - x j) k).trans (h i j)
      simp only [lp.coeFn_sub, Pi.sub_apply] at hcoord
      linarith
    let lower (k : ULift.{u} ℕ) := Set.range fun i => x i k - r i
    have upper (j : I) (k : ULift.{u} ℕ) : x j k + s j ∈ upperBounds (lower k) := by
      rintro _ ⟨i, rfl⟩
      exact compatible i j k
    have bounded (k : ULift.{u} ℕ) : BddAbove (lower k) :=
      ⟨_, upper i₀ k⟩
    let z (k : ULift.{u} ℕ) := sSup (lower k)
    have lower_le (i : I) (k : ULift.{u} ℕ) : x i k - r i ≤ z k :=
      le_csSup (bounded k) (Set.mem_range_self i)
    have le_upper (j : I) (k : ULift.{u} ℕ) : z k ≤ x j k + s j :=
      csSup_le ⟨_, Set.mem_range_self i₀⟩ (upper j k)
    have hz : Memℓp z ∞ := by
      apply memℓp_infty
      refine ⟨‖x i₀‖ + (r i₀ + s i₀), ?_⟩
      rintro _ ⟨k, rfl⟩
      have hcoord : |x i₀ k| ≤ ‖x i₀‖ := by
        simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero (x i₀) k
      change ‖z k‖ ≤ _
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · linarith [lower_le i₀ k, neg_abs_le (x i₀ k), hs i₀]
      · linarith [le_upper i₀ k, le_abs_self (x i₀ k), hr i₀]
    refine ⟨⟨z, hz⟩, fun i => ⟨positiveSup_le (hr i) ?_, positiveSup_le (hs i) ?_⟩⟩
    · intro k
      rw [lp.coeFn_sub, Pi.sub_apply]
      change x i k - z k ≤ r i
      linarith [lower_le i k]
    · intro k
      rw [lp.coeFn_sub, Pi.sub_apply]
      change z k - x i k ≤ s i
      linarith [le_upper i k]

private theorem boundedSequences_not_finite :
    ¬ FiniteDimensional ℝ BoundedSequences.{u} := by
  intro hfinite
  let e : ULift.{u} ℕ → BoundedSequences.{u} := fun i => lp.single ∞ i (1 : ℝ)
  let forget : BoundedSequences.{u} →ₗ[ℝ] (ULift.{u} ℕ → ℝ) :=
    { toFun := fun x => x
      map_add' := lp.coeFn_add
      map_smul' := lp.coeFn_smul }
  have he : LinearIndependent ℝ (forget ∘ e) := by
    classical
    convert Pi.linearIndependent_single_one (ULift.{u} ℕ) ℝ using 1
    funext i j
    simp [forget, e]
  have : Finite (ULift.{u} ℕ) := (he.of_comp forget).finite
  exact not_finite (ULift.{u} ℕ)

private theorem boundedSequences_disprove_target : ¬ wishpool_target_prop.{u} := by
  intro h
  obtain ⟨_, _, _, e, _⟩ := h BoundedSequences positiveSup
    positiveSup_isAsymmetricNorm positiveSup_isQHyperconvex
  exact boundedSequences_not_finite
    (FiniteDimensional.of_injective e.toLinearMap e.injective)

theorem wishpool_disproof : ¬ wishpool_target_prop :=
  boundedSequences_disprove_target
