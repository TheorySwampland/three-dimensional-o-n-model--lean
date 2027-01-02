module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Insert.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Recenter.Radius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The lower covariance is subexponential as a formal multilinear series. Its support and body may vary throughout the selected window. -/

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

open Meet.Weight (Room)
open Chain.Scale.Report (layers)
open Real (exp)
open scoped Topology

variable {T : ℕ → ℕ} {A₀ : ℕ → ℝ}

open Meet.Green (Controlled rate_pos)
open Asymptotics
variable {σ : Type*} {l : Filter σ} {r₀ j₀ : σ → ℕ}
    {M : σ → List Signal.Mark} {a : σ → ℝ} {b : ℕ}

theorem controlled (hw : PositiveScale g w) (hT : Room g w A₀ T)
    (hu : Trace.Source g T v.K (layers Z) U)
    (hb : ∀ t, Baseline U t 0)
    (hq : ∀ t V a, Selection.Path.origin (U 0 V a t) = entries (Z t) V a)
    (hs : ∀ k, ∀ᶠ t in g, SameLaw p U t k) (i : I)
    (ht : Tendsto r₀ l g)
    (he : ∀ᶠ u in l, window w (r₀ u) ≤ 2*window a u)
    (hf : ∀ᶠ u in l, Fits w S b (r₀ u) (j₀ u) (M u)) :
    Controlled l (Lag.Recenter.radius a)
      (fun u => amount d mark (r₀ u) (j₀ u) (M u) i) := by
  intro k ε hε
  obtain ⟨C₀,hC,h⟩ := sparse d mark hw hT hu hb hq hs i k b
    (show (0:ℝ) < ε/4 by positivity)
  refine Asymptotics.IsBigO.of_bound (‖(Arm.sample X k).restore‖ * C₀) ?_
  filter_upwards [ht.eventually h,he,hf] with u hv he hf
  rw [Real.norm_of_nonneg (rate_pos ..).le,mul_assoc]
  refine (Arm.represent_bound (mul_nonneg hC (Real.exp_pos _).le)
    (hv (j₀ u) (M u) hf)).trans ?_
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hC) (norm_nonneg (Arm.sample X k).restore)
  rw [Meet.rate,Real.exp_le_exp,Lag.Recenter.window_radius]
  linarith only [mul_le_mul_of_nonneg_left he hε.le,hε]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert
end
