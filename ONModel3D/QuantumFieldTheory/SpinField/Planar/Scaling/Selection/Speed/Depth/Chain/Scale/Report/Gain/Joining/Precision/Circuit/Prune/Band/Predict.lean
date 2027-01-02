module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Band.Split
import Mathlib.Tactic.Positivity

/-! Test just the conditional mean of the given inner observable. A single rare event in the outer band carries the unsettled part. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open MeasureTheory Filter
open Chain.Scale.Report.Gain.Joining.Precision
open Forest (value)
open QFTInfra.Foundation (Point)
open Letter.Packet.Field.Annulus (within beyond band)
open Recovery.Strong.Magnetic (info info_le)
open scoped Classical

variable {μ : FieldLaw 2} {x : Point 2} {R M ε : ℝ} {X H : Field 2 → ℝ}

def overflow (μ : FieldLaw 2) (x : Point 2) (R M ε : ℝ) (X : Field 2 → ℝ) :=
  flag (M/ε) (μ.toMeasure[X | info (band x R)])

theorem overflow_measurable (μ : FieldLaw 2) (x : Point 2) (R M ε : ℝ)
    (X : Field 2 → ℝ) : Measurable[info (band x R)] (overflow μ x R M ε X) :=
  flag_measurable stronglyMeasurable_condExp.measurable _

theorem overflow_rare (x : Point 2) (R : ℝ) (hn : 0 ≤ᵐ[μ.toMeasure] X)
    (hM : value μ.toMeasure X ≤ M) (hε : 0 < ε) :
    value μ.toMeasure (overflow μ x R M ε X) ≤ ε := by
  have hl := info_le (band x R)
  exact flag_rare (stronglyMeasurable_condExp.measurable.mono hl le_rfl)
    integrable_condExp (condExp_nonneg hn) ((integral_condExp hl).le.trans hM) hε

theorem Markov.overflow_cut (h : Markov μ) (hr : 0 < R)
    (hx : Measurable[info (within x R)] X) (hX : MemLp X 2 μ.toMeasure)
    (hh : Measurable[info (beyond x R)] H) (hH : MemLp H 2 μ.toMeasure)
    (hn : 0 ≤ᵐ[μ.toMeasure] H) (hM : 0 ≤ M) (hε : 0 < ε) :
    value μ.toMeasure (H*X) ≤ M/ε*value μ.toMeasure H +
      value μ.toMeasure (H*overflow μ x R M ε X*X) := by
  have hU := sup_le (info_le (band x R)) (info_le (beyond x R))
  have hp : μ.toMeasure[X | info (band x R) ⊔ info (beyond x R)] =ᵐ[μ.toMeasure]
      μ.toMeasure[X | info (band x R)] :=
    Portion.barrier_of_conditional (h x R hr) hx hX
  have hH' : Measurable[info (band x R) ⊔ info (beyond x R)] H := hh.mono le_sup_right le_rfl
  have hZ : Measurable[info (band x R)] (μ.toMeasure[X | info (band x R)]) :=
    stronglyMeasurable_condExp.measurable
  have hm := hZ.mono (info_le _) le_rfl
  have hu := flag_measurable (hZ.mono
    (show info (band x R) ≤ info (band x R) ⊔ info (beyond x R) from le_sup_left) le_rfl) (M/ε)
  unfold overflow
  rw [pairs_barrier hU hp hH' hX hH,pairs_barrier hU hp (hH'.mul hu) hX
    (mem_flag_mul hH hm _)]
  exact flag_cut hm (hX.condExp one_le_two) hH hn (div_nonneg hM hε.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
