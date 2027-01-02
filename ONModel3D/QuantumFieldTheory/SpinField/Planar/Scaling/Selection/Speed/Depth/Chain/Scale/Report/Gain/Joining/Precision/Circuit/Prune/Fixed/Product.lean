module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Trial

/-! For any preassigned finite collection of annuli, pointwise convergence of word probabilities suffices to pay the joint test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Finset Filter MeasureTheory ProbabilityTheory StatisticalMechanics
open Chain.Scale.Report.Gain.Joining
open Chain.Scale.Report.Gain
open Shield
open Shield.Frontier (Bounded reading moment)
open Precision.Portion (Moment)
open QFTInfra.Foundation (Point)
open Critical.Interaction (radius)
open Growth.Private (Volume)
open Reference Reflect.Readout
open scoped Classical Topology

variable {A U I : Type} [Fintype A] [Fintype U] {m : ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {v : Volume ν A U m} {n i : ℕ} {R : I → Set (QFTInfra.Foundation.Point 2)}
    {κ δ r : ℝ}

open Carrier
open Carrier.Contact (Words)
open Recovery.Letter (Word)
variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {T₀ : I → Finset Site} {g : I → (Site → A) → ℝ} {S : Finset Site}
    {Y : (Site → A) → ℝ} {q : Letters A} {p : ℕ → Letters A}

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open Carrier.Balance (Book)
open Recovery.Letter.Restart.Symmetry (Group3)
open History (Stage)
variable [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m₀ j j₀ L₀ N : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {o : Tier.Route A (Word A m)} {J : Word A m → Law U} {b : U → A}
    {G : Book (Word A m) U} {s : List (Stage (Word A m × U))}
    {t : Carrier.Balance.Track A o J b G} {β : Group3 →* Equiv.Perm A}
    {p₀ : Letters (Word A m)} {ι : Type} {l : Filter ι} [l.NeBot]
    {κ₀ κ₁ d E H ε : ℝ} {z : Calibration.Series β hc N H}
    {f : Experiment.Family ι A ν m}
    (h : Experiment.Supply l f t z s j₀ j L₀ κ₀ κ₁ ε d E p₀)

open Real (exp log)

variable {T D : ℝ}

theorem tested_words (hw : Words atTop h.process.law q)
    (hk : 0 < κ) (hd : 0 < δ) (hr : 0 < r) (hu : r ≤ 1)
    (he : 3*δ ≤ r^4) (hT : 1 ≤ T) (hD : 0 ≤ D) (ht : Tested f l t T κ δ D) :
    Paid q T (κ*δ/2) (T*(2*r)) D := by
  intro I _ v hv d₀
  refine (ht v hv d₀).mono fun n hn => ?_
  have ha := Raw.Gate.charge h hw (charge_nonneg v d₀ hT hD) hk hd hr hu he hn
  rw [charge,Real.exp_add,mul_comm (log T),Real.exp_natCast_mul,
    Real.exp_log (zero_lt_one.trans_le hT),position_count,mul_assoc,← mul_pow] at ha
  exact ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
