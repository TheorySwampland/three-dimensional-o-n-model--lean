module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Finance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Parameters

/-! Use the calibrated volume sequence and a common restart for all retained shells. Pay the total number of visits once after taking the entire product. -/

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

def charge [Fintype I] (p : I → Spot) (d : I → ℕ) (T D : ℝ) :=
  D * bill p + log T * (∑ i, d i : ℕ)

def Tested (f : Experiment.Family ι A ν m) (l : Filter ι)
    (t : Carrier.Balance.Track A o J b G) (T κ δ D : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (p : I → Spot), Wide p →
    ∀ d : I → ℕ, ∃ᶠ n in atTop, ∀ᶠ i in atTop, ∀ᶠ u in l,
      Raw.Gate.Financed (f.volume t u) i n (annuli p T d) κ δ (charge p d T D)

variable {T D : ℝ} {P : ℝ} {M₀ : ℕ}

theorem charge_nonneg [Fintype I] (p : I → Spot) (d : I → ℕ) (hT : 1 ≤ T) (hD : 0 ≤ D) :
    0 ≤ charge p d T D :=
  add_nonneg (mul_nonneg hD (expense_nonneg _ _))
    (mul_nonneg (Real.log_nonneg hT) (Nat.cast_nonneg _))

set_option maxHeartbeats 950000 in
theorem tested_paid (hq : Trace.Strict q) (hm : 1 ≤ m) (hM : 0 < M₀) (hP : 0 < P)
    (hw : Precision.VolumeAt h.process.strict hq (width m) (M₀+1) P)
    (hk : 0 < κ) (hd : 0 < δ) (hr : 0 < r) (hu : r ≤ 1)
    (he : 3*δ ≤ r^4) (hT : 1 ≤ T) (hD : 0 ≤ D) (ht : Tested f l t T κ δ D) :
    Paid q T (κ*δ/2) (T*(2*r)) D := by
  have hB : (1:ℝ) < width m := by exact_mod_cast (show 1 < width m by unfold width; omega)
  have hV : Precision.Volume h.process.strict hq (width m) (M₀+1) := ⟨P,hP,hw⟩
  have h₀ := Experiment.words (hV.boxes hB) hB hM
  intro I _ v hv d₀
  refine (ht v hv d₀).mono fun n hn => ?_
  have ha := Raw.Gate.charge h h₀ (charge_nonneg v d₀ hT hD) hk hd hr hu he hn
  rw [charge,Real.exp_add,mul_comm (log T),Real.exp_natCast_mul,
    Real.exp_log (zero_lt_one.trans_le hT),position_count,mul_assoc,← mul_pow] at ha
  exact ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
