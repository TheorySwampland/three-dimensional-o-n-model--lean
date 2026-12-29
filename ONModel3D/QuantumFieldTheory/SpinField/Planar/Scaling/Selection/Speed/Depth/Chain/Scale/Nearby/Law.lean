module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Nearby.Source
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Frame

/-! Select the magnetic source of the fixed report using the measured
dimension of the cluster law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Nearby

open Critical Filter MeasureTheory NonGaussian Reference
open Meet.Restart
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (Group3 Adapted Arranged Invariant bits)
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open UniqueCFT.Report (Law)
open scoped Classical RealInnerProductSpace Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {μ : FieldLaw 2}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {ρ : Group3 →* Equiv.Perm A} {q r m N : ℕ} {ψ : RealTest}
    {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {e : Tag.Gain} {ε d δ τ freq z t : ℝ} {g : ↥(box N) → RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}

theorem law (u : Rule hν hS h hψ freq δ τ g m z t) (hp : p ≠ 0)
    (hμ : μ ∈ clusterLaws ν S p) (hw : Equator.Rigid.Measured ν S p) (hm : 0 < m)
    (hready : ∀ᶠ L in approach ν S p μ, Tag.Ready ν (1/2) 2 g m z t L)
    (ha : Adapted f R ρ) (hi : Invariant ψ) (hg : Arranged g)
    (hmargin : let K := Tagged.Omit.channel ψ f R e freq g m z t
      ∃ a : ℝ, 0 < a ∧ a < 1/2 ∧ Letter.Packet.Field.Margin K a) :
    let K := Tagged.Omit.channel ψ f R e freq g m z t
    ∃ (c : Spacing) (v : Depth.Radial.Magnetic.Spin.Source μ (Equator.Law.dimension p μ) m
      (A × Tag.Bits)), (joint hν S p μ c).NeBot ∧
      v.K = K ∧ v.U.letter = bits ρ ∧
      Letter.Packet.Field.Marked μ v.W ψ e.val (freq * (c.val / gain μ)) τ ∧
      ∀ L B x, Tendsto (fun n => entries (letters hν S h ψ freq g m z t L n) B x)
        (axis ν S p μ m L) (𝓝 (entries v.q B x)) := by
  obtain ⟨c, hc⟩ := joint_neBot hν hS hp hμ
  rw [← joint_eq hν hS hp hμ hc] at hready
  obtain ⟨v, hv⟩ := source u hp hμ (Letter.Packet.Field.Radial.of_measured hν hS hp hw hμ)
    hc hm hready ha hi hg hmargin
  exact ⟨c, v, hc, hv⟩

theorem base {Q : FieldLaw 2} {Δ : ℝ} (v : Letter.Packet.Field.Model Q Δ m A)
    (h : Letter.Packet.Field.Low.Inner v) (hΔ : Δ ≤ 3) :
    ∃ (n : ℕ) (g : (↥(box n) → A) → ℝ),
      ⟪((Depth.Radial.Magnetic.Spin.Source.ofModel v).cylinder g).read v.system,
        Stress.Fusion.Odd.Magnet.state (normalizedKernel Q) Δ 0⟫ ≠ 0 := by
  obtain ⟨n, f, _, hf⟩ := Depth.Radial.Magnetic.Spin.frame v h hΔ
  refine ⟨n, f 0, ?_⟩
  change ⟪(v.cylinder (f 0)).read v.system, Stress.Fusion.Odd.Magnet.state (normalizedKernel Q) Δ 0⟫ ≠ 0
  rw [hf 0 0, ite_eq_left rfl]
  exact one_ne_zero

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Nearby
end
