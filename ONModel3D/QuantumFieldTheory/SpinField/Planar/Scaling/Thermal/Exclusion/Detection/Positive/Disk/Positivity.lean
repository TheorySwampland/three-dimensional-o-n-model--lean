module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Trials

/-! Detect positivity of a magnetic state with continuous
nonnegative observations weighted by the true cut amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Split

open Cross.Plane (State value agrees)
open CenterPlane (observed)

def plus (F : Observable) : Observable :=
  ⟨fun σ => max (F σ) 0,F.continuous.max continuous_const⟩

theorem plus_on {F : Observable} (hf : DependsOn F (plane 0)) :
    DependsOn (plus F) (plane 0) :=
  fun _ _ he => congrArg (fun a => max a 0) (hf he)

theorem trial_one (h : ℕ) : 0 ≤ᵐ[vacuum] value (trial h 1) := by
  change 0 ≤ᵐ[vacuum] value (project0 (weight h * 1))
  rw [mul_one]
  exact EventuallyLE.trans (condExp_nonneg (m := observed 2 (plane 0))
    (.of_forall fun σ => (weight_pos h σ).le)) (projected _).symm.le

theorem trial_value {F : Observable} (hf : DependsOn F (plane 0)) :
    value (trial h F) =ᵐ[vacuum] ⇑F * value (trial h 1) := by
  simpa only [mul_one] using trial_mul (h := h) hf 1

theorem trial_plus {F : Observable} (hf : DependsOn F (plane 0)) :
    Lp.posPart (Cross.Plane.embed (trial h F)) = Cross.Plane.embed (trial h (plus F)) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_posPart (Cross.Plane.embed (trial h F)),
    agrees (trial h F),agrees (trial h (plus F)),trial_value (h := h) hf,
    trial_value (h := h) (plus_on hf),trial_one h] with σ hp hx hy he he' hk
  rw [hp,hx,hy,he,he',Pi.mul_apply,Pi.mul_apply]
  change max (F σ * value (trial h 1) σ) 0 = max (F σ) 0 * value (trial h 1) σ
  rw [max_mul_of_nonneg _ _ hk,zero_mul]

def Light (v : State) : Prop := 0 ≤ᵐ[vacuum] ⇑(Cross.Plane.embed v)

theorem light_origin : Light origin := by
  have he := (agrees origin).trans (projected 1)
  exact EventuallyLE.trans (condExp_nonneg (m := observed 2 (plane 0))
    (.of_forall fun _ => zero_le_one)) he.symm.le

private theorem check {x : Cross.Space} (hx : 0 ≤ ⟪x,Lp.posPart (-x)⟫_ℝ) :
    0 ≤ᵐ[vacuum] ⇑x := by
  have he : ⟪x,Lp.negPart x⟫_ℝ = -‖Lp.negPart x‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def,L2.inner_def,← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_negPart_eq_max x] with σ ht
    rw [Real.inner_apply,Real.inner_apply,ht]
    rcases le_total 0 (x σ) with h | h
    · rw [max_eq_right (neg_nonpos.mpr h),zero_mul,mul_zero,neg_zero]
    rw [max_eq_left (neg_nonneg.mpr h)]
    ring
  have hz : Lp.negPart x = 0 := by
    change 0 ≤ ⟪x,Lp.negPart x⟫_ℝ at hx
    rw [he] at hx
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (neg_nonneg.mp hx) (sq_nonneg _)))
  have ht := Lp.coeFn_negPart_eq_max x
  rw [hz] at ht
  filter_upwards [ht,Lp.coeFn_zero ℝ 2 vacuum] with σ he hz
  rw [hz] at he
  exact neg_nonpos.mp ((le_max_left _ _).trans_eq he.symm)

theorem light_of_trials {x : State}
    (hx : ∀ F : Observable, DependsOn F (plane 0) → (∀ σ, 0 ≤ F σ) →
      0 ≤ ⟪x,trial h F⟫_ℝ) : Light x := by
  have he (z : State) : 0 ≤ ⟪Cross.Plane.embed x,Lp.posPart (Cross.Plane.embed z)⟫_ℝ := by
    refine (dense_trials h).induction_on (p := fun v =>
      0 ≤ ⟪Cross.Plane.embed x,Lp.posPart (Cross.Plane.embed v)⟫_ℝ) z
      (isClosed_le continuous_const (continuous_const.inner (𝕜 := ℝ)
        (Lp.continuous_posPart.comp Cross.Plane.embed.continuous))) fun F => ?_
    rw [trial_plus F.property,Cross.Plane.embed.inner_map_map]
    exact hx _ (plus_on F.property) fun _ => le_max_right ..
  apply check
  rw [← map_neg]
  exact he _

end Split

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
