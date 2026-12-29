module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Nearby.Adjacent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Marked
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Match
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Match
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Symmetry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Omit.Initial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Return
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Line

/-! The fixed physical channel has a normalized magnetic source at
each conformal cluster where its initial preparations still hold. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Nearby

open Critical Filter MeasureTheory NonGaussian Reference Stress
open Meet.Restart
open Meet.Restart.Layer (Cubic)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter.Restart.Symmetry (Group3 Adapted Arranged Invariant bits site site_add site_box)
open Equator.Rigid (normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open UniqueCFT.Report (Law)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {μ : FieldLaw 2} {c : Spacing} {Δ' : ℝ}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {ρ : Group3 →* Equiv.Perm A} {q r m N : ℕ} {ψ : RealTest}
    {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {e : Tag.Gain} {ε d δ τ freq z t : ℝ} {g : ↥(box N) → RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}

theorem source (u : Rule hν hS h hψ freq δ τ g m z t) (hp : p ≠ 0)
    (hμ : μ ∈ clusterLaws ν S p) (s : Letter.Packet.Field.Radial.System μ Δ')
    (hc : (joint hν S p μ c).NeBot) (hm : 0 < m)
    (hready : ∀ᶠ L in joint hν S p μ c, Tag.Ready ν (1/2) 2 g m z t L)
    (ha : Adapted f R ρ) (hi : Invariant ψ) (hg : Arranged g)
    (hw : let K := Tagged.Omit.channel ψ f R e freq g m z t
      ∃ a : ℝ, 0 < a ∧ a < 1/2 ∧ Letter.Packet.Field.Margin K a) :
    let K := Tagged.Omit.channel ψ f R e freq g m z t
    ∃ v : Depth.Radial.Magnetic.Spin.Source μ Δ' m (A × Tag.Bits),
      v.K = K ∧ v.U.letter = bits ρ ∧
      Letter.Packet.Field.Marked μ v.W ψ e.val (freq * (c.val / gain μ)) τ ∧
      ∀ L B x, Tendsto (fun n => entries (letters hν S h ψ freq g m z t L n) B x)
        (axis ν S p μ m L) (𝓝 (entries v.q B x)) := by
  intro K
  have hsteps (k : ℕ) : ∀ᶠ L in joint hν S p μ c,
      Tag.Ready ν (1/2) 2 g m z t ((combine m)^[k] L) :=
    (Tagged.revisit hν hS hp hμ s.covariance hc m k).eventually hready
  obtain ⟨T, v, hv, hT, haxis⟩ := u.stationary hp hμ s.covariance hc hm hready
  obtain ⟨a, ha₀, ha₁, hmargin⟩ := hw
  obtain ⟨W, hW, happroach⟩ := Letter.Packet.Field.realize
    (Recovery.Layer.Match.Sphere.conformal_map s.covariance c.val) Tagged.Omit.interior
    hv ha₀ ha₁ hmargin (Tagged.tight h freq hψ)
    (summable u hp hμ s.covariance hc hsteps) hT
  have hclose := Letter.Packet.Field.close hν hS hp hμ s.covariance hc hψ
    (u.fixed_match hsteps) happroach
  have hmark := Letter.Packet.Field.marked s.positive h
    (hclose.trans ((min_le_right d (min τ δ)).trans (min_le_left τ δ)))
  have hlimit := hT
  rw [← hv.table] at hlimit
  let C : Cubic Group3 K v := {
    site := site.comp (MonoidHom.fst _ _)
    letter := bits ρ
    add := fun w => site_add w.1
    cube := fun w => site_box w.1
    rule := Tagged.Omit.kernel ha hi hg e freq m z t
    law := fun w => Tagged.Omit.invariant_limit (K := K) (Tagged.Omit.kernel ha hi hg e freq m z t w)
      (Tagged.Omit.invariant_initial h ha hi hν hS hμ s.covariance c.val freq w) hlimit }
  have horth : Interaction.OrthogonalLaw (normalizedLaw μ) :=
    Thermal.Infrared.Wedge.Kernel.scaled_orthogonal
      (Equator.Rigid.cluster_orthogonal hν hS hμ) (gain μ)
  have hequiv := Letter.Packet.Field.Symmetry.actual ha hi hg hν hS hμ s.covariance happroach
  let V : Depth.Radial.Magnetic.Spin.Source μ Δ' m (A × Tag.Bits) :=
    ⟨K, v, C, fun _ => rfl, Letter.Packet.Field.rebase μ c W, a, s, horth,
      hW.rebase s.positive, hequiv.rebase s.positive⟩
  exact ⟨V, rfl, rfl, hmark, haxis⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Nearby
end
