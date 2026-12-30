module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Fit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Table.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Table.Report
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Action

/-! Use one selected positive route over the entire family of lookup trajectories and share its exact levels with the physical comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Critical Filter MeasureTheory NonGaussian Reference Stress
open Carrier (Reported reader)
open Carrier.Spin (Covariant)
open Recovery.Layer.Band.Tree (grouped)
open Recovery.Layer.Match Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits Adapted Invariant Arranged)
open Selection.Letter.Packet.Field.Symmetry (Compatible)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Carrier.Tier (Route)
open UniqueCFT.Report (Law)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p ψ : RealTest} {Q : FieldLaw 2} {c : Spacing} {Δ : ℝ}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q r n m : ℕ} {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {e : Tag.Gain} {ε d ξ θ δ τ α γ t η : ℝ} {g : ↥(box n) → RealTest}
    {D : (Tag.Slot (Piece.Row q r) ↥(box n) → ℝ) → Law (A × Tag.Bits)}
    {φ : Group3 →* Equiv.Perm A} {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}

/-- One positive cascade works for every initial lattice radius. -/
theorem route (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hc : (Meet.Restart.joint hν S p Q c).NeBot)
    (u : Lookup.Prepared hν hS p Q Δ c h hψ φ ξ θ δ τ α γ t g D m)
    (w : Ladder.Runs hν hS p Q c h hψ ξ g m ((width m:ℝ)^Δ) t D η) (hη : 0 < η) :
    let z := (width m:ℝ)^Δ
    ∃ b : Route (A × Tag.Bits) (Word (A × Tag.Bits) m),
    b.kernel = Meet.Terminal.rule (Lookup.interior ψ f g m z D) 0 ∧
      ∀ L : ℕ, (∀ᶠ i in Chain.axis ν S p Q m L, Chain.accepted ν g m z t L i) ∧
        ∀ᶠ i in Chain.axis ν S p Q m L, b.Valid (grouped
          (Lookup.masked hν hS h hψ (Chain.accepted ν g m z t L) ξ g m z D L i) m) η := by
  intro z
  obtain ⟨G,hG,Z,_,_,_,_,H,v,start⟩ := w
  obtain ⟨b,hb,hv⟩ := v.route (Meet.Terminal.rule (Lookup.interior ψ f g m z D) 0) H hη
  refine ⟨b,hb,fun L => ?_⟩
  have hm : 0 < m := one_le_two.trans u.wide
  have hs := Chain.on_axis hν hS hp hQ hc hm L
  have ha : ∀ᶠ i in Chain.axis ν S p Q m L, Chain.accepted ν g m z t L i :=
    hs.eventually (u.ready 0)
  refine ⟨ha,?_⟩
  filter_upwards [(start L).filter_mono (show Chain.axis ν S p Q m L ≤ atTop from inf_le_left),
    hs.eventually hG,ha] with i hi hg hi'
  exact hv _ (hi hg hi')

/-- The common route used for the actual calibration also supplies every
translated moving window for the covering and washing estimates. -/
theorem motion {B H χ : ℝ} (ha : Adapted f R φ) (hi : Invariant ψ) (hg : Arranged g)
    (hD : Lookup.Approximation (Normalize.table ↥(box n) t (Tag.channel e R ξ)) B H χ D)
    (u : Lookup.Prepared hν hS p Q Δ c h hψ φ ξ θ δ τ α γ t g D m) (hε : ε ≤ η)
    {b : Route (A × Tag.Bits) (Word (A × Tag.Bits) m)}
    (hb : b.kernel = Meet.Terminal.rule (Lookup.interior ψ f g m ((width m:ℝ)^Δ) D) 0)
    (L : ℕ) (hacc : ∀ᶠ i in Chain.axis ν S p Q m L, Chain.accepted ν g m ((width m:ℝ)^Δ) t L i)
    (hv : ∀ᶠ i in Chain.axis ν S p Q m L, b.Valid (grouped
      (Lookup.masked hν hS h hψ (Chain.accepted ν g m ((width m:ℝ)^Δ) t L)
        ξ g m ((width m:ℝ)^Δ) D L i) m) η) :
    let z := (width m:ℝ)^Δ
    let β := bits φ
    let l₀ := Chain.axis ν S p Q m L
    let y := Lookup.letters hν S h ψ ξ g m z t D L
    let P := Lookup.masked hν hS h hψ (Chain.accepted ν g m z t L) ξ g m z D L
    ∃ κ₀ > (0:ℝ), κ₀ ≤ 1 ∧ ∀ {κ : ℝ}, 0 < κ → κ ≤ κ₀ →
      (∀ᶠ i in l₀, Reported ν (y i) (P i) κ η ∧ Covariant β (reader (P i)) ∧
        Witness ν b η κ (β half) (y i) (y (i+1))) ∧
      ∀ {l : Filter ℕ} {w : ℕ → ℝ}, Meet.PositiveScale l₀ w → Reserve l₀ w → l ≤ l₀ →
        ∀ t M : ℕ, Opening.Moving ν b η κ (β half) l w M (fun n => Report.layers y (n+t)) := by
  intro z β l₀ y P
  have hm : 0 < m := one_le_two.trans u.wide
  have ht : l₀ ≤ atTop := inf_le_left
  have hk : Compatible β (Lookup.channel ψ f g m z D) := Lookup.Symmetry.kernel ha hi hg hD m z
  obtain ⟨κ₀,hκ₀,hκ₁,hrep⟩ := Carrier.Spin.Table.reported u.joint.rule hD hm L
  refine ⟨κ₀,hκ₀,hκ₁,fun {κ} hκ hκ' => ?_⟩
  have hh : ∀ᶠ i in l₀, Reported ν (y i) (P i) κ η ∧ Covariant β (reader (P i)) ∧
      Witness ν b η κ (β half) (y i) (y (i+1)) := by
    filter_upwards [hrep.filter_mono ht,hacc,hv] with i hr hx hy
    have hc : Covariant β (reader (P i)) := Carrier.Spin.Table.masked_turn
      hν hS h hψ ha hi _ ξ hk L i
    have hu := Carrier.Tier.reported_mono hr hκ hκ' hε
    exact ⟨hu,hc,Witness.of_rule (Lookup.interior ψ f g m z D) hb hu hc hy
      (Carrier.Spin.Table.push_letters hx)⟩
  exact ⟨hh,fun {_ _} hw hr hl => moving_of_actual (p := y) hν hw hr hl ht
    (hh.mono fun _ h => h.2.2)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
