module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Signed
import Mathlib.Tactic.Abel

/-! Signed probes are traceless, even before averaging and without
any tensor symmetry assumption. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local

open Critical MeasureTheory Stress.Fixed
open QFTInfra.LatticeMaximalCorrelation (shift_sub shift_shift)
open QFTInfra.LatticeMaximalCorrelation renaming shift → move
open Difference (step)

theorem commute (i j : Fin 3) (X : Observable) :
    difference i (difference j X) = difference j (difference i X) := by
  simp only [difference, shift_sub, shift_shift]
  rw [add_comm (step i) (step j), add_comm (-step i) (step j),
    add_comm (step i) (-step j), add_comm (-step i) (-step j)]
  abel

def Probe.trace (P : Probe) : C(SpinConfiguration 2, ℝ) :=
  ∑ k, P.2 k k

theorem trace_signed {n : ℕ} (B : Finset Site) (W : Fin n → Site → ℝ)
    (l : Fin n → Fin 2) (ν : ProbabilityMeasure (SpinConfiguration 2)) (i j : Fin 3)
    (y : Site) :
    Probe.trace (signed B W l ν i j y) = 0 := by
  have he : strain B W l i j = strain B W l j i := commute _ _ _
  simp only [Probe.trace, signed, column, Prod.snd_sub, Pi.sub_apply,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  apply sub_eq_zero.mpr
  ext σ
  exact congrArg (fun X : Observable => move (-y) X σ) he

theorem Probe.trace_sum {ι : Type*} (s : Finset ι) (F : ι → Probe) :
    Probe.trace (∑ i ∈ s, F i) = ∑ i ∈ s, Probe.trace (F i) := by
  simp only [Probe.trace, Prod.snd_sum, Finset.sum_apply]
  rw [Finset.sum_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local
end
