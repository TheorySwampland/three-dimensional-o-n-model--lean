module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A bounded holomorphic function has a quadratic Taylor remainder with a
constant that depends only on the bound and the radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Smooth

open Metric Set

/-- The remainder on one complex line. -/
theorem line_remainder {f : ℂ → ℂ} {R K : ℝ} (hR : 1 < R) (hf : DifferentiableOn ℂ f (ball 0 R))
    (hK : ∀ z ∈ ball (0:ℂ) R, ‖f z‖ ≤ K) : ‖f 1 - f 0 - deriv f 0‖ ≤ 4*K/R^2 := by
  have hR₀ : 0 < R := one_pos.trans hR
  have h₀ : (0:ℂ) ∈ ball (0:ℂ) R := mem_ball_self hR₀
  have h₁ : (1:ℂ) ∈ ball (0:ℂ) R := by simpa using hR
  have hm : MapsTo f (ball 0 R) (closedBall (f 0) (2*K)) := fun z hz => by
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hK z hz,hK 0 h₀])
  have hg : ∀ z ∈ ball (0:ℂ) R, ‖dslope f 0 z‖ ≤ 2*K/R := fun z hz =>
    Complex.norm_dslope_le_div_of_mapsTo_ball hf hm hz
  have hd : DifferentiableOn ℂ (dslope f 0) (ball 0 R) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h₀)).mpr hf
  have hm' : MapsTo (dslope f 0) (ball 0 R) (closedBall (dslope f 0 0) (2*(2*K/R))) := fun z hz => by
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hg z hz,hg 0 h₀])
  have h := Complex.norm_dslope_le_div_of_mapsTo_ball hd hm' h₁
  have he : dslope (dslope f 0) 0 1 = f 1 - f 0 - deriv f 0 := by
    rw [dslope_of_ne _ one_ne_zero,slope_def_field,dslope_of_ne _ one_ne_zero,slope_def_field,
      dslope_same]
    simp
  rw [he] at h
  refine h.trans_eq ?_
  field_simp
  ring

/-- The remainder in all directions inside a ball of half the radius. -/
theorem quadratic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {φ : E → ℂ} {R K : ℝ}
    (hR : 0 < R) (hφ : DifferentiableOn ℂ φ (ball 0 (2*R))) (hK : ∀ z ∈ ball (0:E) (2*R), ‖φ z‖ ≤ K)
    {u h : E} (hu : ‖u‖ < R) (hh : ‖h‖ < R) :
    ‖φ (u+h) - φ u - fderiv ℂ φ u h‖ ≤ 4*K/R^2 * ‖h‖^2 := by
  rcases eq_or_ne h 0 with rfl | hne
  · simp
  have hn : 0 < ‖h‖ := norm_pos_iff.mpr hne
  let f (t : ℂ) := φ (u + t • h)
  have hmaps : MapsTo (fun t : ℂ => u + t • h) (ball 0 (R/‖h‖)) (ball 0 (2*R)) := fun t ht => by
    rw [mem_ball_zero_iff] at ht ⊢
    have : ‖t‖ * ‖h‖ < R := (lt_div_iff₀ hn).mp ht
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul]
    linarith
  have hf : DifferentiableOn ℂ f (ball 0 (R/‖h‖)) :=
    hφ.comp (by fun_prop) hmaps
  have hr := line_remainder ((one_lt_div hn).mpr hh) hf fun t ht => hK _ (hmaps ht)
  have hu' : u ∈ ball (0:E) (2*R) := by
    rw [mem_ball_zero_iff]
    linarith
  have hd : deriv f 0 = fderiv ℂ φ u h := by
    have h₁ : HasFDerivAt φ (fderiv ℂ φ u) (u + (0:ℂ) • h) := by
      rw [zero_smul,add_zero]
      exact (hφ.differentiableAt (isOpen_ball.mem_nhds hu')).hasFDerivAt
    have h₂ : HasDerivAt (fun t : ℂ => u + t • h) h 0 := by
      simpa using ((hasDerivAt_id (0:ℂ)).smul_const h).const_add u
    exact (h₁.comp_hasDerivAt (0:ℂ) h₂).deriv
  rw [hd] at hr
  simp only [f,one_smul,zero_smul,add_zero] at hr
  refine hr.trans_eq ?_
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Smooth
end
