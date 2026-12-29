module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Evaluation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Moment contraction for finite reports and single-site deletion. -/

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

theorem localize_moment (S : Finset Site) (f : Hilbert q) (p : ℕ) (hp : 1 ≤ p) :
    eLpNorm ((source hk).localize S f) p q.toMeasure ≤ eLpNorm f p q.toMeasure := by
  rw [eLpNorm_congr_ae (Meet.Terminal.localize_ae hk S f)]
  exact eLpNorm_condExp_le_eLpNorm _ (by exact_mod_cast hp)

include hk in
theorem condition_moment (i : Site) (f : Hilbert q) (p : ℕ) (hp : 1 ≤ p) :
    eLpNorm (condition q i f) p q.toMeasure ≤ eLpNorm f p q.toMeasure := by
  have ht := tendstoInMeasure_of_tendsto_Lp (puncture_limit hk i f)
  exact eLpNorm_le_of_tendstoInMeasure
    (Eventually.of_forall fun j => localize_moment hk (puncture i j) f p hp) ht
    (fun _ => (Lp.memLp _).aestronglyMeasurable)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
