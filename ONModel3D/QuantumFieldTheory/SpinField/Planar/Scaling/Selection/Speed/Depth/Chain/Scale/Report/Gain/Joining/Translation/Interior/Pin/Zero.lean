module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Pin.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial.Mean

/-! The base coefficient is fixed by the unpriced marginal and the two empty graph values. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Pin

open MeasureTheory Filter Finset Reference
open Reflect.Readout (Reads)
open scoped Classical Topology
open Metric Real
open Reversal.Monomial (touch conditioned)
open Reversal.Normalize (total total_regular numerator)
open Translation.Attach (sheet)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {M V : Finset Site} (T : Tilt A) {f : Test A} {s K δ : ℝ}
    (G : ℂ → Finset Site → ℂ)
    (L : (↥M → A) → ℂ → Finset Site → ℂ)

set_option maxHeartbeats 700000

theorem conditioned_zero (hM : M ⊆ T.zone) (p : ↥M → A) :
    conditioned T M p 0 = ↑(entries T.base M p) := by
  have hz (i : Site) : Translation.Vacuum.initial T 0 i = 0 := by
    funext x
    simp [Translation.Vacuum.initial,T.zero]
  rw [conditioned,← Reversal.Monomial.pin_mass T hM p,Complex.ofReal_sum]
  simp only [sheet,hz,add_zero,prod_const_one,Pi.one_apply,mul_one]

theorem gap_zero (hM : M ⊆ T.zone) (p : ↥M → A) (hg : total T.zone G 0 = 1)
    (he : L p 0 ∅ = ↑(entries T.base M p)) (h : ∀ X ⊆ T.zone, X ≠ ∅ → L p 0 X = 0) :
    gap T G L p 0 = 0 := by
  have ht : total T.zone (L p) 0 = ↑(entries T.base M p) := by
    rw [total,sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset T.zone)),he]
    exact fun X hx => h X (mem_powerset.mp hx)
  rw [gap,conditioned_zero T hM,T.partition_zero,ht,hg,sub_self,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Pin
end
