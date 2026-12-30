module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive.Average
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A stationary positive law need not be drawn from a lattice
sensor. Its calibrated potential, screen and charge suffice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive

open Filter Finset MeasureTheory Reference
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (grouped combine)
open Recovery.Letter.Restart.Symmetry (Group3)
open Selection.Meet.Reading (positive)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Tier (Route Symmetric Respects average)
open Balance (Schedule Screened Charged Update)

local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m I : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {β : Group3 →* Equiv.Perm A} {κ δ η d D d' D' : ℝ} {hκ : 0 < κ}
    {μ : Schedule} {r : Route A (Word A m)} {ν : ProbabilityMeasure Ω}

variable {l l₀ : Filter ℕ} {w : ℕ → ℝ}

variable {p : ℕ → Letters A} {f : ℕ → ∀ n, Word A n → ℝ}

theorem Prepared.stationary
    (hh : ∀ᶠ i in l, Homogeneous (p i)) (hp : ∀ᶠ i in l, Lower (p i) κ)
    (hs : ∀ᶠ i in l, K.push (p i) = p i) (hβ : ∀ᶠ i in l, Symmetric β (p i))
    (hf : ∀ k : ℕ, 1 ≤ k → ∃ d > (0:ℝ), ∃ D > (0:ℝ),
      ∀ᶠ i in l, Relative.Calibrated (p i) k d D (f i))
    (he : ∃ d > (0:ℝ), ∃ D > (0:ℝ),
      ∀ᶠ i in l, ∀ h : ∀ V x, 0 < entries (p i) V x, Screened μ r (p i) h d D)
    (hg : ∀ k : ℕ, 1 ≤ k → ∃ d > (0:ℝ), ∃ D > (0:ℝ),
      ∀ᶠ i in l, ∀ (a : Homogeneous (p i)) (b : ∀ V x, 0 < entries (p i) V x)
        (c : K.push (p i) = p i), Charged μ r a a b b c k d D (f i) (f i)) :
    Prepared β K hκ μ r l w (fun n _ => p n) (fun n _ => f n) := by
  apply Drive.constant
  intro k hk
  obtain ⟨d₀,hd₀,D₀,hD₀,hf⟩ := hf k hk
  obtain ⟨d₁,hd₁,D₁,hD₁,he⟩ := he
  obtain ⟨d₂,hd₂,D₂,hD₂,hg⟩ := hg (2*k) (by omega)
  let d := min d₀ (min d₁ d₂)
  let D := max D₀ (max D₁ D₂)
  refine ⟨d,lt_min hd₀ (lt_min hd₁ hd₂),D,hD₀.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hh,hp,hs,hβ,hf,he,hg] with i hh hp hs hβ hf he hg
  have h : Calibrated β κ k d D (p i) (f i) :=
    ⟨hh,hp,hβ,hf.mono (min_le_left _ _) (le_max_left _ _)⟩
  have hu := positive hp hκ
  exact ⟨h,h,calibrated_average hβ hu hk h.calibrated,hs,
    (he hu).mono hD₁.le ((min_le_right _ _).trans (min_le_left _ _))
      ((le_max_left _ _).trans (le_max_right _ _)),
    (hg hh hu hs).mono ((min_le_right _ _).trans (min_le_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive
