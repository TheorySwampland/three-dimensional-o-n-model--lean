module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Sensor
import Mathlib.Tactic.Linarith

/-! Choose the analytic initial graph for the tagged reader and use its
projected base in the whole sequence. Each private rule is the actual
lookup on the prescribed child observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Filter Network Network.Flow Acceleration
open Network.Eliminate (low)
open Calibration.High (Supply)
open Network.Flow.Slot (Mass scale)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open UniqueCFT.Report (Law)
open Letter.Period.Magnetic.Report (Step Replacement)
open Letter.Period.Magnetic.Initial
open scoped Classical Topology

namespace Bare.Rooted

variable {κ A : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype A] {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {η θ : Wide} (X₀ : Supply κ Q Δ p d u η)
    {β M a n m j i ℓ : ℕ} {H δ C P D σ ε T : ℝ}

local notation "r" => Subtype.val (scale X₀.F ℓ)
local notation "B" => X₀.F.ratio.val

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

open Letter.Period.Magnetic
open Speed.Depth.Chain.Lookup.Symmetry

variable {c e t b₀ C₀ : ℝ}

open Critical
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (bits)
open Letter.Packet.Field.Radial (System)
open Reference (Reader)
open Gain.Ladder (tri width_tri)

variable {w N₀ : ℕ} {q : ℝ} {ρ : Group3 →* Equiv.Perm A}

open MeasureTheory
open Meet.Restart.Tagged (reader)
open Gain.Carrier.Common (HarmonicStart)
open Letter.Packet.Field (rebase)

variable [MeasurableSpace A] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {J : Type} {ψ : RealTest} {i₀ j₀ : ℕ} {α ξ d₀ k₀ δ₀ : ℝ}
    {f : Piece.Row i₀ j₀ → RealTest} {g : J → RealTest} {E : Tag.Gain}
    {R₀ : Tag.Vector (Piece.Row i₀ j₀) → Law A}
    {D₀ : (Tag.Slot (Piece.Row i₀ j₀) J → ℝ) → Law (A × Tag.Bits)}
    {c₀ : Spacing} {V : ℝ → Reader (A × Tag.Bits)}

theorem tagged_blocks (hp : X₀.F.period = (3:ℝ)^w) (hd : (M:ℝ)+4 < d)
    (sp : Flow.Spectrum Q Δ) (hg : Supply.Gap σ Q Δ d) (k : ℕ)
    (hw : η.val < θ.val) (hθ : θ.val ≤ 1/10)
    (hs : Δ+4*σ < 3/2) (hl : Placement.loss X₀.F θ.val ≤ σ)
    (b : Euclidean.Range u r H δ)
    (P₀ : Calibration.Stationary.Support ψ f g D₀) (htu : P₀.outer < u) (hb : 1 ≤ b₀)
    (h : Tag.Fits ν α f R₀ E d₀) (hT : HarmonicStart R₀)
    (hc : 0 < c) (hV : Interval.Segment (bits ρ) (reader h ψ ξ) ((reader h ψ ξ).law 0) c k₀ δ₀ e V)
    (hv : ∀ y, |y-c| ≤ e → Interval.Leg.Cell (bits ρ) (rebase Q c₀ (V y)) ∧
      Interval.Leg.coefficient sp.system (rebase Q c₀ (V y)) = y)
    (aux : ℕ → Prop)
    (haux : ∀ᶠ j in atTop, let m := tri j
      let Γ := Letter.Packet.Sensor.step Δ (Chain.Lookup.channel ψ f g m ((width m:ℝ)^Δ) D₀)
      aux m ∧ Interval.Estimate c e
        (fun y => Interval.Leg.coefficient sp.system (Γ (rebase Q c₀ (V y)))) ∧
      ∀ y, |y-c| ≤ e → Interval.Leg.Cell (bits ρ) (Γ (rebase Q c₀ (V y))))
    {G : Initial.Layout X₀.F u P₀.inner} :
    let R := (X₀.atWidth θ hθ).replacement hg sp k
    Reading.Sheet θ R G sp.system N₀ →
    ∃ Y : ℝ → A × Tag.Bits → Mass X₀.F u, AnalyticAt ℝ Y Δ ∧
      (∀ z, ∑ t, Y z t = Report.vacuum X₀.F u θ) ∧
      (∀ z, |z-Δ| ≤ σ → Represents G θ z (Y z) (rebase Q c₀ (reader h ψ ξ))) ∧
      Sensed X₀ M w ℓ H δ R ρ (Orbit.project (bits ρ) (Y Δ)) hw hθ hg.positive
        (sub_pos.mpr (hV.small.trans_lt (half_lt_self hc))) P₀.outer b₀
        (fun m => Chain.Lookup.channel ψ f g m ((width m:ℝ)^Δ) D₀)
        (fun m => Chain.Lookup.interior ψ f g m ((width m:ℝ)^Δ) D₀) aux := by
  intro R L
  obtain ⟨Y,hY,ht,he⟩ := tagged G θ L.pos sp.positive (by linarith only [L.pos,hs]) hl Q c₀ h hT
    (P₀.inside _) ξ
  have hy := he Δ (by simpa only [sub_self,abs_zero] using L.pos.le)
  obtain ⟨Z,hZ⟩ := Reading.start L hy (Interval.Leg.initial_background h ψ ξ) hc hV hv
  refine ⟨Y,hY,ht,he,?_⟩
  erw [← hZ]
  exact sensor_blocks X₀ hp hd sp hg k hw hθ hs hl b hV.positive
    (hV.small.trans_lt (half_lt_self hc)) P₀.outer_mem.1.le htu hb P₀.positive
    (fun m => Chain.Lookup.channel ψ f g m ((width m:ℝ)^Δ) D₀)
    (fun m => Chain.Lookup.interior ψ f g m ((width m:ℝ)^Δ) D₀)
    (fun m => P₀.expansion m Δ) aux haux L Z

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
