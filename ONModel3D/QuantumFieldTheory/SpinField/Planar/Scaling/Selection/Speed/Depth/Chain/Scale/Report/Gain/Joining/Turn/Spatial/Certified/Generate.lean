module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Stable.Spatial.Generate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Certified.Flexible
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Initial.Tagged
import Mathlib.Tactic.Linarith

/-! Choose the labelled harmonic family once, using its original value to enter the attraction basin and its certified values on all samples. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Filter Network Network.Flow Acceleration
open Network.Eliminate (low)
open Calibration.High (Supply)
open Network.Flow.Slot (Mass scale)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open UniqueCFT.Report (Law)
open Letter.Period.Magnetic Letter.Period.Magnetic.Initial
open Speed.Depth.Chain.Lookup.Symmetry
open Critical MeasureTheory NonGaussian Stress
open Gain.Ladder (tri width_tri)
open Equator.Rigid (normalizedKernel)
open Stress.Fusion.Odd (Full)
open scoped Classical Topology

namespace Bare.Rooted.Stable.Spatial

variable {κ A : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {η θ : Wide} (X₀ : Supply κ Q Δ p d u η) {w l k M : ℕ}
    {H σ ε T : ℝ} {book : Flow.Mark.Book κ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {p₀ ψ : RealTest} {c : Spacing} {e : Tag.Gain} {i j n : ℕ}
    {f : Piece.Row i j → RealTest} {R : Tag.Vector (Piece.Row i j) → Law A}
    {d₀ : ℝ} {h : Tag.Fits ν ε f R e d₀} {hψ : Stair.Interior ψ}
    {ρ : Group3 →* Equiv.Perm A} {ξ θ₀ δ₀ τ α γ t η₀ : ℝ}
    {g : ↥(box n) → RealTest}
    {D : (Tag.Slot (Piece.Row i j) ↥(box n) → ℝ) → Law (A × Tag.Bits)}

set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

open Letter.Packet.Field (rebase)
open Reference (Reader)
open Meet.Restart.Tagged (reader)
open Gain.Carrier.Common (HarmonicStart)

variable {c₁ r₁ k₁ δ₁ : ℝ} {V : ℝ → Reader (A × Tag.Bits)}

theorem certified_generate (sp : Flow.Spectrum Q Δ) (hσ : 0 < σ) (hs : Δ+4*σ < 3/2)
    (hgap : low Q Δ (Δ+4*σ) = low Q Δ Δ) (hfull : Full (normalizedKernel Q) Δ)
    (P₀ : Calibration.Stationary.Support ψ f g D)
    (hT : HarmonicStart R) (hc : 0 < c₁)
    (hV : Interval.Segment (bits ρ) (reader h ψ ξ) ((reader h ψ ξ).law 0) c₁ k₁ δ₁ r₁ V)
    (hv : ∀ y, |y-c₁| ≤ r₁ → Interval.Leg.Cell (bits ρ) (rebase Q c (V y)) ∧
      Interval.Leg.coefficient sp.system (rebase Q c (V y)) = y)
    (haux : ∀ᶠ j in atTop, let m := tri j
      let Γ := Letter.Packet.Sensor.step Δ (Chain.Lookup.channel ψ f g m ((width m:ℝ)^Δ) D)
      Interval.Leg.Evidence hν hS p₀ Q Δ c h hψ ρ ξ θ₀ δ₀ τ α γ t g D η₀ σ m ∧
      Interval.Estimate c₁ r₁
        (fun y => Interval.Leg.coefficient sp.system (Γ (rebase Q c (V y)))) ∧
      ∀ y, |y-c₁| ≤ r₁ → Interval.Leg.Cell (bits ρ) (Γ (rebase Q c (V y)))) :
    CertifiedGenerates Q Δ σ sp P₀ ρ (rebase Q c (reader h ψ ξ))
      (sub_pos.mpr (hV.small.trans_lt (half_lt_self hc)))
      (Interval.Leg.Evidence hν hS p₀ Q Δ c h hψ ρ ξ θ₀ δ₀ τ α γ t g D η₀ σ) := by
  intro κ _ _ _ p d u _ η θ X w M k book hp hd hk hu htu he hi hw hθ hl
  have hd' : 3 ≤ d := by linarith only [hd,Nat.cast_nonneg (α := ℝ) M]
  have hg : Supply.Gap σ Q Δ d :=
    ⟨hσ,by linarith only [hd',hs,hσ],hgap⟩
  obtain ⟨G⟩ := Initial.layout X.h.fit.one X.h.upper P₀.inner_mem.1 hu
  obtain ⟨l,hl',h₁⟩ := ((eventually_gt_atTop 0).and haux).exists
  obtain ⟨L⟩ := observed_sheet X h₁.1 hl' hp hd' sp hg hs hθ hl hfull he hi hk G
  obtain ⟨Y,hY,ht,hr⟩ := Initial.Moving.tagged G θ L.pos sp.positive (by linarith only [hσ,hs]) hl Q c h hT
    (P₀.inside _) ξ
  have hy := hr Δ (by simpa only [sub_self,abs_zero] using hσ.le)
  obtain ⟨Z,hZ⟩ := Reading.start L hy.original (Interval.Leg.initial_background h ψ ξ) hc hV hv
  obtain ⟨δ,hδ,hd₀,h₀,hrange⟩ := mesh_range X
  refine ⟨G,hg,Y,hY,ht,(fun d hd => (hr d hd).original),hr,c₁,δ,hδ,hd₀,h₀,?_⟩
  filter_upwards [hrange] with l hℓ
  filter_upwards [hℓ] with H hH b₀ hb
  erw [← hZ]
  have hstart := Letter.Period.Magnetic.Recovery.Local.Start.observed (A := A) L X.c
    (fun i => (X.atWidth θ hθ).leg sp hg k i) c₁
  exact sensor_blocks X _ hp hd sp hg k hw hθ hs hl hH hV.positive
    (hV.small.trans_lt (half_lt_self hc)) P₀.outer_mem.1.le htu hb P₀.positive
    (fun m => Chain.Lookup.channel ψ f g m ((width m:ℝ)^Δ) D)
    (fun m => Chain.Lookup.interior ψ f g m ((width m:ℝ)^Δ) D)
    (fun m => P₀.expansion m Δ) _ (fun _ ev => Experiment.Price.compatible ev) haux hstart L Z

end Bare.Rooted.Stable.Spatial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
