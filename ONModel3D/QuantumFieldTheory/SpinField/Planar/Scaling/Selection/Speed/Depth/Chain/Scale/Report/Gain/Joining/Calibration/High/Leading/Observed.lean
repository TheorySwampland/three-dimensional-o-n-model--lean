module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading.Arc
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Interpret.Socket

/-! The common neighbourhood controls all three operations at once:
the Gram reading, finite renewal, and colour replacement at an
arbitrary remote socket. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply

open Network Network.Flow Filter Stress
open Network.Eliminate (low)
open Network.Flow.Joint.Change (exterior)
open Interpret (Stamp Realizes)
open Critical.Interaction (Kernel UnitTwoPoint)
open Spherical (Data Arbitrary)
open Letter.Packet.Field.Annulus.Symmetry.Physical (Sample)
open Equator.Rigid (normalizedKernel)
open Letter.Period.Magnetic.Initial.Window (shrink)
open scoped Classical Topology Ring

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u σ : ℝ} {η : Wide} {k : ℕ} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)

structure Observed (h : Gap σ Q Δ d) (k : ℕ) (v : Table.Map X.F.Tone)
    (t : Stamp X.h X.m.a X.o v) : Prop where
  magnetic : X.Magnetic σ k v t
  chain : Realizes X.h X.c X.m.a t.state t.chain (X.gram v)⁻¹ʳ (exterior X.F X.h X.o v)
  renewal : ∀ O : Family, Mark.Book.Remote X.F O → ∀ n z,
    X.viewNew v O (shrink X.h n z) = X.viewNew v O (X.arc n v z)
  colour : ∀ O : Family, Mark.Book.Remote X.F O → ∀ I, Mark.Orbit.project I = I → ∀ i n,
    X.viewNew v O (shrink X.h n (I i)) = X.viewNew v O (X.compressed v h k i n I)

theorem observed_along {I : Type*} {l : Filter I} [l.NeBot] {K : I → Kernel 2}
    {δ : I → ℝ} {P : I → FieldLaw 2} {v : I → Table.Map X.F.Tone}
    {ν : Collision.State} (s : Spectrum Q Δ) (h : Gap σ Q Δ d)
    (hd : 3 ≤ d) (hp : Δ+2*σ ≤ 3)
    (ha : Sample ν (normalizedKernel Q)) (hf : Fusion.Odd.Full (normalizedKernel Q) Δ)
    (hk : 0 < k) (hc : Arbitrary l K δ Q Δ) (hs : ∀ᶠ i in l, Data (P i) (K i) (δ i))
    (ht : ∀ᶠ i in l, UnitTwoPoint (K i) (δ i)) (hv : Tendsto v l (𝓝 X.base))
    (hδ : Tendsto δ l (𝓝 Δ)) :
    ∀ᶠ i in l, ∀ t : Stamp X.h X.m.a X.o (v i),
      X.RealLaw (K i) (δ i) t → X.Observed h k (v i) t := by
  filter_upwards [X.magnetic_along s h ha hf hk hc hs ht hv hδ,
    hv.eventually X.realizes,hv.eventually X.socket,
    hv.eventually (X.replaces (k := k) hd h hp s)] with i hm hr hu he t hl
  have hmag := hm t hl
  exact ⟨hmag,hr t,hu t,he t hmag⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply
end
