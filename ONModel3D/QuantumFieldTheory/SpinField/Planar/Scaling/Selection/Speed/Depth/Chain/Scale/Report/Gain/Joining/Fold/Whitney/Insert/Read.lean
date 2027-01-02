module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Insert.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Align.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Truncate.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Truncate.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Coin

/-! Read the local covariance on the measured time-zero law, with no normalization of its magnetic reference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert

open Critical Filter Reference PowerSeries WordJet
open Meet.Reading (positive Hilbert)
open Lag (sites core product)
open Lag.Panel (localWords field)
open Actual.Ancestor.Insert (pair)
open Meet.Resolvent (Sequence)
open Actual Potential
open Selection.Letter.Packet.Field (Model)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open scoped Classical

variable {A X I : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [Fintype I] [FiniteDimensional ℝ X] {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g : Filter ℕ} {w : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {p : Potential.Profile v g w Z D hκ r f S χ} {B : OrthonormalBasis I ℝ X}
    (d : Directions p B)
    (mark : Fin 2 → A → ℝ) (u : List Signal.Mark)

set_option maxHeartbeats 1450000
set_option maxRecDepth 4096

open Actual.Ancestor Meet
open Meet.Reading (project)
open Potential.Posterior (crop)

local notation "G₀" => measured_rows (Jet.row p.R p.F)
local notation "Q₀" => fun t => Test.sample (Z t) (positive (p.hz t) hκ)
local notation "W₀" => fun t => localWords (Meet.Reading.Sample.law ((Q₀) t)) (G₀ t)

open TreeJet (table Baseline Kernel)
open Lag.Align (Through)
open Lag.Panel (coefficient_mul)
open Finset
open Relay.Truncate (center_cost from_envelope)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance (crop_zero)
variable {j t k : ℕ} {U : ℤ → Reference.Expansion ℕ A X}

def SameLaw (p : Potential.Profile v g w Z D hκ r f S χ)
    (U : ℤ → Reference.Expansion ℕ A X) (t k : ℕ) : Prop :=
  ∀ Y a, Through k (U 0 Y a t) ((localWords
    (Test.sample (Z t) (positive (p.hz t) hκ)).law
    (measured_rows (Jet.row p.R p.F) t)) 0 Y a 0)

theorem SameLaw.read (h : SameLaw p U t k) (hb : Baseline U t 0)
    {Y : Finset Site} (j : ℕ) (x : X) (g : (↥Y → A) → Direction)
    (b : ℕ) (hb' : b ≤ k) :
    coeff b (Lag.read (W₀ t) 0 j x g) = coeff b ((table hb Y x).law g) := by
  rw [Lag.read,TreeJet.Model.law,map_sum,map_sum]
  refine sum_congr rfl fun a _ => ?_
  refine coefficient_mul (k := k) ?_ (fun _ _ => rfl) b hb'
  intro r hr
  change coeff r (Profile.ray (W₀ t 0 Y a 0) x) = coeff r (Profile.ray (U 0 Y a t) x)
  rw [Profile.ray,Profile.ray,coeff_mk,coeff_mk,h Y a r hr]

theorem SameLaw.pair (h : SameLaw p U t k) (hb : Baseline U t 0)
    {Y : Finset Site} (j : ℕ) (x : X) (f : (↥Y → A) → ℝ) (g : (↥Y → A) → Direction) :
    coeff k (pair (Lag.read (W₀ t) 0 j x) f g) = coeff k (pair (table hb Y x).law f g) := by
  have ht := h.read hb (Y := Y) j x
  rw [Actual.Ancestor.Insert.pair,Actual.Ancestor.Insert.pair,map_sub,map_sub]
  exact congrArg₂ (· - ·)
    (coefficient_mul (ht (fun a => g a * C (f a))) (ht (fun _ => 1)) k le_rfl)
    (coefficient_mul (ht g) (ht (fun a => C (f a))) k le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert
end
