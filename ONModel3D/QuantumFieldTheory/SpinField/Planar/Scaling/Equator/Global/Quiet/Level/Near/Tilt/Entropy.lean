module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Tilt.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Reference.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Continuity
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Continuity
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Family.Mixture
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A centered change small in tilted mean square has small
entropy relative to the constant background. The continuity
estimate is applied only to this pair of vectors. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Tilt

open Critical Filter MeasureTheory Real
open Planar.Recovery.Plane (space future)
open Planar.Recovery.Strong.Magnetic (info)
open UniqueCFT.Entropy.PulseWord.Algebra (Approximable)
open NormedSpace (normalize norm_normalize)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {x η : H} {A t : ℝ}

theorem entropy (hm : Approximable M) (hη : ‖η‖ = 1) (hx : ‖x‖ = 1)
    (hA : 0 ≤ A) (hp : Prepares M η x A) (ht : 0 < t) (ht' : t ≤ 1)
    (he : ‖x-η‖ ≤ t^15) :
    Reference.price M η x ≤ 5000000000*(1+18*A)^2*t := by
  have hs : Prepares M η η A := by
    intro k hk
    have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    have h₁ := log_nonneg hk'
    refine ⟨1,one_mem _,ContinuousLinearMap.opNorm_le_bound _ (exp_pos _).le (fun z => by rw [one_apply_eq_self]; exact le_mul_of_one_le_left (norm_nonneg _) (one_le_exp (Nat.cast_nonneg k))),?_⟩
    rw [one_apply_eq_self,sub_self,norm_zero]
    positivity
  have hh := Near.budget_difference hm hη (Read.slit_prepared hA hp) (Read.slit_prepared hA hs)
    hx hη ht ht' he
  rw [Corner.Mix.reading_unit hx,Corner.Mix.reading_unit hη,Corner.Linear.cost,
    Corner.Linear.cost,(Relative.relative_self M hη).2,sub_zero] at hh
  exact hh

omit [CompleteSpace H] in
theorem normalized (hη : ‖η‖ = 1) (hx : 1 ≤ ‖x‖) :
    ‖normalize x-η‖ ≤ 2 * ‖x-η‖ := by
  have hv := zero_lt_one.trans_le hx
  have he : ‖x-normalize x‖ = ‖x‖-1 := by
    rw [NormedSpace.normalize,show x - ‖x‖⁻¹ • x = (1 - ‖x‖⁻¹) • x by rw [sub_smul,one_smul],norm_smul,Real.norm_of_nonneg
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ hx)),sub_mul,one_mul,inv_mul_cancel₀ hv.ne']
  have hh := norm_sub_le_norm_sub_add_norm_sub (normalize x) x η
  rw [norm_sub_rev (normalize x) x,he] at hh
  linarith only [hh,hη,norm_sub_norm_le x η]

variable {Q P : FieldLaw 2} {J : space Q →ₗᵢ[ℂ] H}
    {u y : Field 2 → ℝ} {he : MemLp (fun w => exp (y w)) 2 Q.toMeasure}

omit [CompleteSpace H] in
theorem distance (h : Law J P y) (hz : J (expVector he) ≠ 0)
    (hu : MemLp (fun w => exp (y w)*exp (u w)) 2 Q.toMeasure)
    (hf : AEStronglyMeasurable[info future] u Q.toMeasure)
    (hi : Integrable (fun w => (exp (u w)-1)^2) P.toMeasure)
    (hn : 1 ≤ ‖wave J he hu‖) (ht : 0 < t)
    (hb : (∫ w, (exp (u w)-1)^2 ∂P.toMeasure) ≤ (t^15/2)^2) :
    ‖normalize (wave J he hu) - normalize (J (expVector he))‖ ≤ t^15 := by
  have hv : MemLp (fun w => exp (y w) * exp 0) 2 Q.toMeasure := by simpa only [exp_zero,mul_one] using he
  have he' : wave J he (u := fun _ => 0) hv = normalize (J (expVector he)) := by
    have hw : lift hv = lift he := by
      apply Lp.ext
      filter_upwards [lift_ae hv,lift_ae he] with w hw hw'
      rw [hw,hw',exp_zero,mul_one]
    rw [wave,hw]
    rfl
  have ha := compare h hz hu hv hf aestronglyMeasurable_const (by simpa only [exp_zero] using hi)
  rw [he',exp_zero] at ha
  exact (normalized (norm_normalize hz) hn).trans
    ((mul_le_mul_of_nonneg_left (le_of_sq_le_sq (ha.trans hb) (by positivity)) zero_le_two).trans_eq
      (mul_div_cancel₀ _ two_ne_zero))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Tilt
end
