module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fresh.Marginal
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fresh.Refill
import Mathlib.Tactic

/-! Fresh readings for the joint law in the resampling estimate. Only the spin dimension and the coupling enter the moment constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fresh

open MeasureTheory Finset
open Four.Stream
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ENNReal

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph N V E} {m : ℕ} {Δ C K R : ℝ} {t : E → ℝ}


variable (h : Resample.Valid G t m Δ C R) (K : ℝ)

include h

theorem spin (i : V) :
    Reading (Resample.joint G t m Δ C K R) (fun z => G.A z.2.2.1.1 i true) (cost N G.β) :=
  spin_reading G ((measurable_pi_apply i).comp measurable_snd.snd.fst.fst) (spin_map h K i)

theorem center (e : E) :
    Reading (Resample.joint G t m Δ C K R) (fun z => z.2.2.1.2 (e,true)) (cost N G.β) :=
  center_reading N G.pos ((measurable_pi_apply _).comp measurable_snd.snd.fst.snd)
    (center_map h K e)

theorem spin_pos (i : V) :
    ∀ᵐ z ∂Resample.joint G t m Δ C K R, 0 < ‖G.A z.2.2.1.1 i true‖ :=
  (spin h K i).pos

theorem center_pos (e : E) :
    ∀ᵐ z ∂Resample.joint G t m Δ C K R, 0 < ‖z.2.2.1.2 (e,true)‖ :=
  (center h K e).pos

theorem spin_log (i : V) :
    Integrable (fun z => Real.log ‖G.A z.2.2.1.1 i true‖ ^ 4) (Resample.joint G t m Δ C K R) ∧
      (∫ z, Real.log ‖G.A z.2.2.1.1 i true‖ ^ 4 ∂Resample.joint G t m Δ C K R) ≤ cost N G.β :=
  (spin h K i).log

theorem center_log (e : E) :
    Integrable (fun z => Real.log ‖z.2.2.1.2 (e,true)‖ ^ 4) (Resample.joint G t m Δ C K R) ∧
      (∫ z, Real.log ‖z.2.2.1.2 (e,true)‖ ^ 4 ∂Resample.joint G t m Δ C K R) ≤ cost N G.β :=
  (center h K e).log

theorem positive :
    ∀ᵐ z ∂Resample.joint G t m Δ C K R, (∀ i, 0 < ‖G.A z.2.2.1.1 i true‖) ∧
      (∀ e, 0 < ‖z.2.2.1.2 (e,true)‖) :=
  (ae_all_iff.mpr (spin_pos h K)).and (ae_all_iff.mpr (center_pos h K))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fresh
end
