module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angular.Sample
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The unnormalized diagonal lattice plane has an extra factor of
eight in degree six. Its local quadratic forms retain their sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angular

open Filter MeasureTheory Critical NonGaussian Stress.Fixed
open Angle (diagonal LocalPositive)
open Complex

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {t : ℕ → ℝ} {X : ℕ → Observable} {k : Fin 3}
    {A : Table u ν t X} {f : ℂ → ℂ}

theorem Sample.diagonal_re (h : Sample A k f) {z : ℝ} (hz : z < 1) :
    (diagonal f z).re = 8 * A.H 2 ![none,none] (pair k (1-z) (1+z)) := by
  have hp : 0 < 1-z := by linarith
  have he := h (1-z) hp ((1+z)/(1-z))
  rw [mul_div_cancel₀ _ hp.ne'] at he
  have hu : 1+z^2 ≠ 0 := by positivity
  have hh : (1+((1+z)/(1-z))^2)^3 * ((1-z)^6 *
      A.H 2 ![none,none] (pair k (1-z) (1+z))) / (1+z^2)^3 =
      8*A.H 2 ![none,none] (pair k (1-z) (1+z)) := by
    field_simp
    ring
  rw [diagonal,Angle.normal,← ofReal_one,← ofReal_sub,← ofReal_add,← ofReal_div,he,
    ← ofReal_pow,← ofReal_add,← ofReal_pow,← ofReal_mul,← ofReal_pow,← ofReal_add,
    ← ofReal_pow,← ofReal_div,ofReal_re]
  exact hh

theorem Sample.diagonal (h : Sample A k f)
    (hp : LocalPositive (fun z => (A.H 2 ![none,none] (pair k (1-z) (1+z)) : ℂ))) :
    LocalPositive (diagonal f) := by
  obtain ⟨δ,hδ,hp⟩ := hp
  refine ⟨min δ (1/2),lt_min hδ (by norm_num),?_⟩
  intro ι _ c x hx
  have hv := hp ι c x fun i => (lt_min_iff.mp (hx i)).1
  refine (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) hv).trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hi := abs_lt.mp (lt_min_iff.mp (hx i)).2
  have hj := abs_lt.mp (lt_min_iff.mp (hx j)).2
  rw [h.diagonal_re (by linarith : x i - x j < 1),ofReal_re]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angular
end
