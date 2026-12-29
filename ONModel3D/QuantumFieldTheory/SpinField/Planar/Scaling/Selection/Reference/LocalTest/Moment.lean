module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Report
import Mathlib.Tactic.Positivity

/-! Contraction of every finite moment after observing the whole next layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open MeasureTheory

variable (hk : K.push q = q)

theorem stage_moment (S : Finset Site) (f : Hilbert q) (p : ℕ) (hp : 1 ≤ p) :
    eLpNorm (Reverse.stage (source hk) K q S f) p q.toMeasure ≤
      eLpNorm f p q.toMeasure := by
  refine le_trans ?_ (localize_moment hk (K.support S) f p hp)
  rw [Reverse.stage,Reverse.box_apply,Sample.localize_apply,Sample.projection,
    table_moment q S _ p hp,table_moment q (K.support S) _ p hp]
  apply ENNReal.ofReal_le_ofReal
  exact Real.rpow_le_rpow (sum_nonneg fun x _ =>
    mul_nonneg ((source hk).positive S x).le (pow_nonneg (norm_nonneg _) _))
      (reverse_bound hk S f p) (by positivity)

theorem step_moment (f : Hilbert q) (p : ℕ) (hp : 1 ≤ p) :
    eLpNorm (step hk f) p q.toMeasure ≤ eLpNorm f p q.toMeasure := by
  have ht := tendstoInMeasure_of_tendsto_Lp (Reverse.convergence (source hk) hk f)
  exact eLpNorm_le_of_tendstoInMeasure
    (Eventually.of_forall fun j => stage_moment hk (cubes.box j) f p hp) ht
    (fun _ => (Lp.memLp _).aestronglyMeasurable)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
