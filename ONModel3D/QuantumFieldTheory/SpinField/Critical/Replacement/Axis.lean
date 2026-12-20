module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.SignLimit
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.Gibbs

/-! Continuous coordinates for a frozen sign environment. The upper
hemisphere representative is determined by the orthogonal projection.
All identities include the equator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Sign
open scoped Topology InnerProductSpace NNReal

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
  {Λ Ω S : Finset Site} {u : Spin N} {σ τ : SpinConfiguration N}

theorem continuous_height (u : Spin N) : Continuous (height u) :=
  continuous_const.inner (𝕜 := ℝ) continuous_subtypeVal

theorem continuous_foot (u : Spin N) : Continuous (foot u) :=
  continuous_subtypeVal.sub ((continuous_height u).smul continuous_const)

theorem height_abs (u s : Spin N) : height u (upper u s) = |height u s| := by
  by_cases h : 0 ≤ height u s
  · simp [upper,Sign.flip,h,abs_of_nonneg h]
  · simp [upper,Sign.flip,h,height_mirror,abs_of_neg (lt_of_not_ge h)]

theorem upper_foot (u s : Spin N) : foot u (upper u s) = foot u s :=
  foot_flip _ _ _

theorem upper_val (u s : Spin N) :
    (upper u s).val = foot u s + |height u s| • u.val := by
  rw [← height_abs,← upper_foot u s,foot,sub_add_cancel]

theorem continuous_upper (u : Spin N) : Continuous (upper u) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun s => (upper u s).val)
  simp only [upper_val]
  exact (continuous_foot u).add ((continuous_height u).abs.smul continuous_const)

theorem foot_abs (u s : Spin N) :
    |height u s| = Real.sqrt (1 - ‖foot u s‖^2) := by
  have h := inner_split u s s
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere,one_pow] at h
  rw [show 1 - ‖foot u s‖^2 = height u s ^ 2 by linarith only [h],Real.sqrt_sq_eq_abs]

theorem upper_of_foot {s t : Spin N} (h : foot u s = foot u t) : upper u s = upper u t := by
  apply Subtype.ext
  rw [upper_val,upper_val,foot_abs,foot_abs,h]

theorem upper_sign (u s : Spin N) (b : Bool) :
    upper u (Sign.flip u b (upper u s)) = upper u s :=
  upper_of_foot (foot_signs u s b)

def projection (u : Spin N) (σ : SpinConfiguration N) : Site → SpinSpace N :=
  fun x => foot u (σ x)

def positive (u : Spin N) (σ : SpinConfiguration N) : SpinConfiguration N :=
  fun x => upper u (σ x)

theorem continuous_projection (u : Spin N) : Continuous (projection u) :=
  continuous_pi fun x => (continuous_foot u).comp (continuous_apply x)

theorem continuous_positive (u : Spin N) : Continuous (positive u) :=
  continuous_pi fun x => (continuous_upper u).comp (continuous_apply x)

theorem projection_positive (u : Spin N) (σ : SpinConfiguration N) :
    projection u (positive u σ) = projection u σ :=
  funext fun x => upper_foot u (σ x)

theorem positive_of_projection (he : projection u σ = projection u τ) :
    positive u σ = positive u τ :=
  funext fun x => upper_of_foot (congrFun he x)

theorem positive_idem (u : Spin N) (σ : SpinConfiguration N) :
    positive u (positive u σ) = positive u σ :=
  positive_of_projection (projection_positive u σ)

theorem positive_mirror (u : Spin N) (σ : SpinConfiguration N) :
    positive u (rotateConfig (Sign.mirror u) σ) = positive u σ :=
  funext fun x => upper_of_foot (foot_mirror u (σ x))

def assign (u : Spin N) (σ : SpinConfiguration N) (b : Assignment Λ) : SpinConfiguration N :=
  fillRegion Λ σ (signs u (fun i => σ i.val) b)

theorem assign_in (u : Spin N) (σ : SpinConfiguration N) (b : Assignment Λ)
    {x : Site} (hx : x ∈ Λ) :
    assign u σ b x = Sign.flip u (b ⟨x,hx⟩) (upper u (σ x)) :=
  dite_eq_left hx

theorem assign_out (u : Spin N) (σ : SpinConfiguration N) (b : Assignment Λ)
    {x : Site} (hx : x ∉ Λ) : assign u σ b x = σ x :=
  dite_eq_right hx

theorem projection_assign (u : Spin N) (σ : SpinConfiguration N) (b : Assignment Λ) :
    projection u (assign u σ b) = projection u σ := by
  funext x
  unfold projection
  by_cases hx : x ∈ Λ
  · rw [assign_in u σ b hx,foot_signs]
  · rw [assign_out u σ b hx]

theorem positive_assign (u : Spin N) (σ : SpinConfiguration N) (b : Assignment Λ) :
    positive u (assign u σ b) = positive u σ :=
  positive_of_projection (projection_assign u σ b)

theorem continuous_signs (u : Spin N) (b : Assignment Λ) :
    Continuous (fun σ : SpinConfiguration N => signs u (fun i => σ i.val) b) :=
  (continuous_flipPattern u b).comp (continuous_pi fun i =>
    (continuous_upper u).comp (continuous_apply i.val))

theorem continuous_assign (u : Spin N) (b : Assignment Λ) :
    Continuous (fun σ => assign u σ b) :=
  (continuous_fillRegion Λ).comp (continuous_id.prodMk (continuous_signs u b))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement
end
