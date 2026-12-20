module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.Consistency

/-! Comparison of frozen sign laws with arbitrary ordered exterior
conditions. The same projected environment gives the same internal
heights in absolute value. This extends Sign.W_order to the case
where the two exterior conditions need not be reflections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Sign
open scoped Topology InnerProductSpace NNReal

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
  {Λ Ω S : Finset Site} {u : Spin N} {σ τ : SpinConfiguration N}

def Upward (u : Spin N) (F : SpinConfiguration N → ℝ) : Prop :=
  ∀ σ τ, projection u σ = projection u τ →
    (∀ x, height u (σ x) ≤ height u (τ x)) → F σ ≤ F τ

theorem upward_observe {F : C(Pattern N S,ℝ)} (hf : Increasing u F) :
    Upward u (observe F) :=
  fun _ _ he hh => hf _ _ (fun i => congrFun he i.val) (fun i => hh i.val)

theorem height_assign (he : projection u σ = projection u τ)
    (ht : ∀ x, height u (σ x) ≤ height u (τ x)) (b c : Assignment Λ) (x : Site) :
    height u (assign u σ (b ⊓ c) x) =
      min (height u (assign u σ b x)) (height u (assign u τ c x)) ∧
    height u (assign u τ (b ⊔ c) x) =
      max (height u (assign u σ b x)) (height u (assign u τ c x)) := by
  by_cases hx : x ∈ Λ
  · have hu : upper u (σ x) = upper u (τ x) := congrFun (positive_of_projection he) x
    have hm := height_flip_mono (height_upper u (τ x))
    simp only [assign_in _ _ _ hx,hu,Pi.inf_apply,Pi.sup_apply]
    exact ⟨hm.map_min,hm.map_max⟩
  · simp only [assign_out _ _ _ hx,min_eq_left (ht x),max_eq_right (ht x),and_self]

theorem bond_assign (u : Spin N) (σ : SpinConfiguration N) (b : Assignment Λ) (e : LatticeBond) :
    bondValue N e (assign u σ b) =
      ⟪projection u σ e.1,projection u σ (target e)⟫_ℝ +
        height u (assign u σ b e.1) * height u (assign u σ b (target e)) := by
  rw [bondValue_apply,inner_split u]
  rw [← projection_assign u σ b]
  rfl

theorem factor_order (hβ : 0 ≤ β) (he : projection u σ = projection u τ)
    (ht : ∀ x, height u (σ x) ≤ height u (τ x)) (b c : Assignment Λ) :
    factor u β σ b * factor u β τ c ≤ factor u β σ (b ⊓ c) * factor u β τ (b ⊔ c) := by
  simp only [factor_energy,← Real.exp_add,Real.exp_le_exp,← mul_add]
  apply mul_le_mul_of_nonneg_left _ hβ
  simp only [Pressure.energy_apply,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  have hi := height_assign he ht b c e.1
  have hj := height_assign he ht b c (target e)
  simp only [bond_assign,he,hi.1,hi.2,hj.1,hj.2]
  linarith only [pair_rearrange (height u (assign u σ b e.1)) (height u (assign u σ b (target e)))
    (height u (assign u τ c e.1)) (height u (assign u τ c (target e)))]

variable {F : SpinConfiguration N → ℝ}

theorem Upward.assign_le (hf : Upward u F) (he : projection u σ = projection u τ)
    (ht : ∀ x, height u (σ x) ≤ height u (τ x)) {b c : Assignment Λ} (hb : b ≤ c) :
    F (assign u σ b) ≤ F (assign u τ c) := by
  apply hf _ _ (by rw [projection_assign,projection_assign,he])
  intro x
  have hi := (height_assign he ht b c x).1
  rw [inf_eq_left.mpr hb] at hi
  exact min_eq_left_iff.mp hi.symm

theorem Upward.compare (hf : Upward u F) (hβ : 0 ≤ β) (he : projection u σ = projection u τ)
    (ht : ∀ x, height u (σ x) ≤ height u (τ x)) (Λ : Finset Site) :
    update u β Λ F σ ≤ update u β Λ F τ := by
  have hm : Monotone (fun b : Assignment Λ => F (assign u σ b)) :=
    fun _ _ hb => hf.assign_le rfl (fun _ => le_rfl) hb
  rw [update_quotient,update_quotient,div_le_div_iff₀ (mass_pos _ _ _ _) (mass_pos _ _ _ _)]
  refine (ordered_weighted_sums (factor_pos u β σ) (factor_pos u β τ)
    (factor_order hβ he ht) hm).trans ?_
  apply mul_le_mul_of_nonneg_right _ (mass_pos u β Λ σ).le
  exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (hf.assign_le he ht le_rfl)
    (factor_pos u β τ b).le

theorem Upward.le_plus (hf : Upward u F) (hβ : 0 ≤ β) (Λ : Finset Site)
    (σ : SpinConfiguration N) : update u β Λ F σ ≤ plus u β Λ F σ :=
  hf.compare hβ (projection_positive u σ).symm
    (fun x => (le_abs_self _).trans_eq (height_abs u (σ x)).symm) Λ

theorem Upward.antitone (hf : Upward u F) (hβ : 0 ≤ β) (σ : SpinConfiguration N) :
    Antitone (fun Λ => plus u β Λ F σ) := by
  intro Λ Ω h
  change plus u β Ω F σ ≤ plus u β Λ F σ
  rw [← plus_consistent h]
  apply update_le
  intro b
  exact (hf.le_plus hβ Λ _).trans_eq
    ((plus_assign u β Λ F _ b).trans (plus_positive u β Λ F σ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement
end
