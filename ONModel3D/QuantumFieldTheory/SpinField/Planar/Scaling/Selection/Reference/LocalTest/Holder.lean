module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Regular
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Use two input moments of twice the desired order for multiplication. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [MeasurableSpace A] {q : Letters A}

open MeasureTheory

theorem doubled (p : ℕ) : ENNReal.HolderTriple (↑(2*p:ℕ)) (↑(2*p:ℕ)) (↑p) := by
  constructor
  rw [← two_mul,Nat.cast_mul,Nat.cast_two,ENNReal.mul_inv (by left; norm_num)
    (by left; norm_num),← mul_assoc,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_mul]

variable {f g : Hilbert q}

/-- A pointwise product lives in the original observation Hilbert space
when a fourth moment is available on each factor. -/
def product (hf : MemLp f 4 q.toMeasure) (hg : MemLp g 4 q.toMeasure) : Hilbert q :=
  have : ENNReal.HolderTriple 4 4 2 := by norm_cast; exact_mod_cast doubled 2
  (hf.mul (r := 2) hg).toLp _

theorem product_ae (hf : MemLp f 4 q.toMeasure) (hg : MemLp g 4 q.toMeasure) :
    ⇑(product hf hg) =ᵐ[q.toMeasure] ⇑f * ⇑g :=
  by
    have : ENNReal.HolderTriple 4 4 2 := by norm_cast; exact_mod_cast doubled 2
    exact (hf.mul (r := 2) hg).coeFn_toLp

theorem product_bound (hf : MemLp f 4 q.toMeasure) (hg : MemLp g 4 q.toMeasure) :
    ‖product hf hg‖ ≤ lpNorm f 4 q.toMeasure * lpNorm g 4 q.toMeasure := by
  have : ENNReal.HolderTriple 4 4 2 := by norm_cast; exact_mod_cast doubled 2
  have hu : eLpNorm (⇑f * ⇑g) 2 q.toMeasure ≤
      eLpNorm f 4 q.toMeasure * eLpNorm g 4 q.toMeasure :=
    eLpNorm_smul_le_mul_eLpNorm hf.aestronglyMeasurable hg.aestronglyMeasurable
  rw [Lp.norm_def,eLpNorm_congr_ae (product_ae _ _),← toReal_eLpNorm,← toReal_eLpNorm,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) hu

theorem product_moment (hf : MemLp f 4 q.toMeasure) (hg : MemLp g 4 q.toMeasure)
    (p : ℕ) (hp : MemLp f (↑(2*p:ℕ)) q.toMeasure) (hq : MemLp g (↑(2*p:ℕ)) q.toMeasure) :
    MemLp (product hf hg) p q.toMeasure := by
  have := doubled p
  exact (hp.mul hq).ae_eq (product_ae hf hg).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
