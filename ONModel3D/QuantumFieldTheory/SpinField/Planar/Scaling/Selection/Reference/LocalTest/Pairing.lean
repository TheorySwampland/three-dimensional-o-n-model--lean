module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Holder
import Mathlib.Tactic.Ring

/-! Use the square pairing for a product estimate with one factor in the original norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open MeasureTheory
open scoped RealInnerProductSpace

omit [Fintype A] [MeasurableSingletonClass A] [Nonempty A]
variable {f g : Hilbert q}

theorem product_swap (hf : MemLp f 4 q.toMeasure) (hg : MemLp g 4 q.toMeasure) :
    product hf hg = product hg hf := by
  apply Lp.ext
  refine (product_ae hf hg).trans ?_
  rw [mul_comm]
  exact (product_ae hg hf).symm

theorem product_error (hf : MemLp f 4 q.toMeasure) (hg : MemLp g 4 q.toMeasure)
    (hh : MemLp g 8 q.toMeasure) :
    ‖product hf hg‖^2 ≤ ‖f‖ * (lpNorm f 4 q.toMeasure * lpNorm g 8 q.toMeasure ^ 2) := by
  have : ENNReal.HolderTriple 8 8 4 := by norm_cast; exact_mod_cast doubled 4
  let u : Hilbert q := product hf hg
  let w := product hg hg
  have hw : MemLp w 4 q.toMeasure := (hh.mul hh).ae_eq (product_ae hg hg).symm
  let v := product hf hw
  have he : ‖u‖^2 = ⟪f,v⟫ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def,L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [product_ae hf hg,product_ae hf hw,product_ae hg hg] with z hz hv hw'
    rw [show v z = _ from hv,Pi.mul_apply,show w z = _ from hw',Pi.mul_apply,show u z = _ from hz,Pi.mul_apply]
    simp only [Real.inner_apply]
    ring
  refine (le_of_eq he).trans ((real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)))
  refine (product_bound hf hw).trans (mul_le_mul_of_nonneg_left ?_ lpNorm_nonneg)
  have hj : eLpNorm (⇑g * ⇑g) 4 q.toMeasure ≤
      eLpNorm g 8 q.toMeasure * eLpNorm g 8 q.toMeasure :=
    eLpNorm_smul_le_mul_eLpNorm hh.aestronglyMeasurable hh.aestronglyMeasurable
  rw [sq,← toReal_eLpNorm,← toReal_eLpNorm,← ENNReal.toReal_mul]
  rw [show w = product hg hg from rfl,eLpNorm_congr_ae (product_ae hg hg)]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hh.eLpNorm_ne_top hh.eLpNorm_ne_top) hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
