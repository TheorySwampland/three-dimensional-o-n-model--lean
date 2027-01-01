module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Chosen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Table.Live
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Table.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Table.Report
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Source

/-! Recover the masked sensors, the rotation of each central pixel and the coupled stationary limit on the very same physical axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical Filter MeasureTheory Reference NonGaussian
open Recovery.Letter Recovery.Layer.Match Recovery.Letter.Restart
open Stress
open Recovery.Letter.Restart.Symmetry (Group3 bits Adapted Invariant Arranged)
open Selection.Letter.Packet.Field (Model)
open Meet.Restart (joint)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open Equator.Rigid (normalizedLaw)
open scoped Classical Topology

namespace Reading

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q r m n L : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d ξ θ τ δ η γ t : ℝ} {g : ↥(box n) → RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {h : Tag.Fits ν ε f R e d}
    {hψ : Stair.Interior ψ} {ρ : Group3 →* Equiv.Perm A}
    {D : (Tag.Slot (Piece.Row q r) ↥(box n) → ℝ) → Law (A × Tag.Bits)}
    {Q : FieldLaw 2} {p : RealTest} {Δ : ℝ} {c : Spacing}
    {v : Model Q Δ m (A × Tag.Bits)}

local notation "z₀" => (width m:ℝ)^Δ
local notation "P₀" => Lookup.masked hν hS h hψ (Chain.accepted ν g m z₀ t L) ξ g m z₀ D L
local notation "q₀" => Lookup.letters hν S h ψ ξ g m z₀ t D L

open Recovery.Layer.Band.Tree (grouped)
open Carrier
variable {B H χ η' : ℝ}
   {r₁ : Tier.Route (A × Tag.Bits) (Word (A × Tag.Bits) m)}

local notation "V₀" => Meet.Restart.Tagged.reader h ψ ξ
local notation "l₀" => Chain.axis ν S p Q m L

private theorem same_rule {E : Type} [Fintype E] {K H : Channel (width m) E}
    (h : K = H) (u : Meet.Mixing.Interior K) (v : Meet.Mixing.Interior H) :
    Meet.Terminal.rule u 0 = Meet.Terminal.rule v 0 := by
  subst H
  rfl

set_option maxHeartbeats 1200000 in
theorem station (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hc : (joint hν S p Q c).NeBot)
    (u : Lookup.Prepared hν hS p Q Δ c h hψ ρ ξ θ δ τ η γ t g D m)
    (w : Lookup.Witness hν S p c h ψ ξ τ g t D ρ v)
    (ha : Adapted f R ρ) (hi : Invariant ψ) (hg : Arranged g)
    (hD : Lookup.Approximation (Normalize.table ↥(box n) t (Tag.channel e R ξ)) B H χ D) :
    Nonempty (Probes Q c Δ v.U.letter v.K V₀ v.W) ∧
    Carrier.Spin.Joint.Accompanies hν S p Q m L v.W P₀ ∧
    (∀ i, Carrier.Spin.Covariant v.U.letter (Carrier.reader (P₀ i))) ∧
    (∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ ∀ᶠ i in l₀, Reported ν (q₀ i) (P₀ i) κ ε) ∧
    (∀ r₁ : Tier.Route (A × Tag.Bits) (Word (A × Tag.Bits) m),
      r₁.kernel = Meet.Terminal.rule v.interior 0 →
      ∀ᶠ i in l₀, P₀ (i+1) = Tier.coarse (grouped (P₀ i) m) r₁.kernel) := by
  have hm : 0 < m := (show 1 ≤ 2 by decide).trans u.wide
  have hs : ∀ᶠ i in l₀, Chain.accepted ν g m z₀ t L i :=
    (Chain.on_axis hν hS hp hQ hc hm L).eventually (u.ready 0)
  obtain ⟨κ,hκ,hκ',hr⟩ := Carrier.Spin.Table.reported u.joint.rule hD hm L
  refine ⟨template hψ ha hi w,?_,?_,⟨κ,hκ,hκ',hr.filter_mono inf_le_left⟩,?_⟩
  · intro j hj
    exact Carrier.Spin.Table.live_square (v := v) hp hQ hc hm u.joint.rule hs w.channel w.approach hj
  · rw [w.action]
    intro i
    exact Carrier.Spin.Table.masked_turn hν hS h hψ ha hi _ ξ
      (Lookup.Symmetry.kernel ha hi hg hD m z₀) L i
  intro r₁ he
  have hh : Meet.Terminal.rule v.interior 0 =
      Meet.Terminal.rule (Lookup.interior ψ f g m z₀ D) 0 :=
    same_rule w.channel _ _
  filter_upwards [hs] with i hi
  rw [he,hh]
  exact ite_eq_left hi

end Reading
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
