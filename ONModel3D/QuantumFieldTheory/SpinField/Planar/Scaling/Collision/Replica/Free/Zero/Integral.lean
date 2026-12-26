module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Zero.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! Positive vacuum and symmetries of the two-copy integral for every
real finite-support dose, before any charge comparison. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free

open MeasureTheory StatisticalMechanics.PhaseDiagram
open scoped ComplexConjugate

variable (ν : State) (v : Dose)

theorem mean_const (c : ℝ) : mean ν (fun _ => c) = c := by simp [mean]

theorem mean_pos {F : Sample Site → ℝ} (hc : Continuous F) (hp : ∀ s, 0 < F s) :
    0 < mean ν F := by
  have hi : Integrable (fun z => F (angles z)) (ν.toMeasure.prod ν.toMeasure) :=
    (hc.comp continuous_angles).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [mean,integral_pos_iff_support_of_nonneg (fun z => (hp (angles z)).le) hi,
    Set.eq_univ_of_forall (s := Function.support (fun z => F (angles z)))
      (fun z => (hp (angles z)).ne'),measure_univ]
  exact zero_lt_one

theorem mass_mean : mass ν v = mean ν (tilt v) := by
  simp only [mass, physical, word_nil, one_mul]

theorem mass_pos : 0 < mass ν v := by
  rw [mass_mean]
  exact mean_pos ν (continuous_tilt v) (tilt_pos v)

@[simp] theorem mass_zero : mass ν 0 = 1 := by
  rw [mass_mean,show tilt (0 : Dose) = fun _ => 1 from funext tilt_zero,mean_const]

theorem physical_eq (P N : Legs) :
    physical ν v P N = ∫ z, (product z P N * (tilt v (angles z) : ℂ)).re
      ∂ν.toMeasure.prod ν.toMeasure := by
  simp only [physical,mean,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,product_re]

theorem integrable_product (P N : Legs) :
    Integrable (fun z => product z P N * (tilt v (angles z) : ℂ))
      (ν.toMeasure.prod ν.toMeasure) :=
  ((continuous_product P N).mul (Complex.continuous_ofReal.comp
    ((continuous_tilt v).comp continuous_angles))).integrable_of_hasCompactSupport
      (.of_compactSpace _)

theorem physical_re (P N : Legs) :
    physical ν v P N = (∫ z, product z P N * (tilt v (angles z) : ℂ)
      ∂ν.toMeasure.prod ν.toMeasure).re :=
  (physical_eq ν v P N).trans (integral_re (integrable_product ν v P N))

theorem physical_perm {P P' N N' : Legs} (hp : P.Perm P') (hn : N.Perm N') :
    physical ν v P N = physical ν v P' N' := by
  rw [physical_eq,physical_eq]
  simp only [product_perm _ hp hn]

theorem physical_comm (P N : Legs) : physical ν v P N = physical ν v N P := by
  rw [physical_eq,physical_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  rw [product_comm z P N]
  simp [Complex.mul_re]

theorem tilt_swap (s : Sample Site) : tilt v s.swap = tilt v s := by
  have he (x : Site) : overlap s.swap x = overlap s x := by
    change 2 * XY.re (s.2 x / s.1 x) = _
    rw [← inv_div,XY.re,Circle.coe_inv_eq_conj,Complex.conj_re]
    rfl
  simp only [tilt,action,he]

theorem physical_swap (P N : Legs) : physical ν v (swap P) (swap N) = physical ν v P N := by
  rw [physical_eq,physical_eq]
  refine Eq.trans ?_ (integral_prod_swap (fun z => (product z P N * (tilt v (angles z) : ℂ)).re))
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  rw [product_swap, show angles z.swap = (angles z).swap from rfl, tilt_swap]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free
