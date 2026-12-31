module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Tilt.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Tilt.Transfer
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A centered perturbation increases the norm of the background
vector. Its one-sided Laplace bound controls the change of vector
even when the original magnetic preparation is expensive. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Tilt

open Critical Filter MeasureTheory Real
open Planar.Recovery.Plane (space future)
open Planar.Recovery.Strong.Magnetic (info)
open Selection.Letter.Packet.Field.Plane (zeroMirror)

variable {P Q : FieldLaw 2} {u y : Field 2 → ℝ} {A t : ℝ}

theorem jensen (hi : Integrable u P.toMeasure) (hc : (∫ w, u w ∂P.toMeasure) = 0)
    (he : Integrable (fun w => exp (u w)) P.toMeasure) :
    1 ≤ ∫ w, exp (u w) ∂P.toMeasure := by
  have hh := integral_mono (hi.add (integrable_const (1:ℝ))) he fun w => add_one_le_exp (u w)
  simpa [integral_add hi (integrable_const (1:ℝ)),hc] using hh

theorem centered_distance (hA : 0 < A) (ha : Tame P.toMeasure rate A u)
    (hc : (∫ w, u w ∂P.toMeasure) = 0) (ht : 0 < t) (ht' : t ≤ 1)
    (hh : (∫ w, exp (2*u w) ∂P.toMeasure) ≤ exp (t^30/12)) :
    Integrable (fun w => (exp (u w)-1)^2) P.toMeasure ∧
    (∫ w, (exp (u w)-1)^2 ∂P.toMeasure) ≤ (t^15/2)^2 := by
  have he := ha.exp_mem rate_pos hA
  have hi := he.integrable (by norm_num)
  have hj := jensen ((square hA ha).integrable (by norm_num)) hc hi
  have hi' : Integrable (fun w => exp (2*u w)) P.toMeasure := by
    simp only [two_mul,exp_add]
    exact he.integrable_mul he
  have hk := hi'.sub (hi.const_mul 2)
  have hl : (fun w => (exp (u w)-1)^2) =
      (fun w => exp (2*u w)-2*exp (u w)) + (fun _ => (1:ℝ)) := by
    funext w
    rw [Pi.add_apply,two_mul,exp_add]
    ring
  rw [hl]
  refine ⟨hk.add (integrable_const _),?_⟩
  change (∫ w, exp (2*u w)-2*exp (u w)+1 ∂P.toMeasure) ≤ _
  have hk' : Integrable (fun w => exp (2*u w) - 2*exp (u w)) P.toMeasure := hk
  rw [integral_add hk' (integrable_const _),integral_sub hi' (hi.const_mul _),integral_const_mul,
    integral_const,probReal_univ,one_smul]
  have h₁ := Tame.exp_difference (t^30/12) 0
  rw [exp_zero,sub_zero] at h₁
  have h₂ := mul_le_mul_of_nonneg_left
    ((exp_le_exp.mpr (show t^30/12 ≤ 1 by linarith only [pow_le_one₀ ht.le ht' (n := 30)])).trans
      exp_one_lt_three.le) (show 0 ≤ t^30/12 by positivity)
  linarith only [h₁,h₂,hh,hj]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : space Q →ₗᵢ[ℂ] H} {he : MemLp (fun w => exp (y w)) 2 Q.toMeasure}

theorem one_le_wave (hL : Law J P y) (hy : J (expVector he) ≠ 0)
    (hu : MemLp (fun w => exp (y w)*exp (u w)) 2 Q.toMeasure)
    (hf : AEStronglyMeasurable[info future] u Q.toMeasure)
    (hA : 0 < A) (ha : Tame P.toMeasure rate A u)
    (hc : (∫ w, u w ∂P.toMeasure) = 0) : 1 ≤ ‖wave J he hu‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [one_pow,wave_sq hL hy hu hf]
  have hi := (square hA ha).integrable (by norm_num)
  have hm : Integrable (fun w => u (zeroMirror w)) P.toMeasure :=
    hL.mirror.integrable_comp_of_integrable hi
  have hh : (∫ w, u (zeroMirror w) ∂P.toMeasure) = 0 := by
    have hmeas : AEStronglyMeasurable u (P.toMeasure.map zeroMirror) := by
      rw [hL.mirror.map_eq]
      exact ha.measurable
    rw [← integral_map hL.mirror.measurable.aemeasurable hmeas,hL.mirror.map_eq,hc]
  refine jensen (hm.add hi) ?_ (((ha.comp hL.mirror).add rate_pos ha).exp_mem rate_pos
    (by positivity) |>.integrable (by norm_num))
  rw [integral_add hm hi]
  exact add_eq_zero_iff_eq_neg.mpr (by rw [hc,neg_zero]; exact hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Tilt
end
