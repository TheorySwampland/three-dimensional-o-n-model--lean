module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Adjacent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Identification
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Close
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
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup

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
    {B H χ : ℝ}
    {U : (Tag.Slot (Piece.Row q r) ↥(box N) → ℝ) → Law (A × Tag.Bits)}

theorem source (u : Rule hν hS h hψ freq δ τ g m z t U)
    (hU : Approximation (Normalize.table ↥(box N) t (Tag.channel e R freq)) B H χ U)
    (hp : p ≠ 0)
    (hμ : μ ∈ clusterLaws ν S p) (s : Letter.Packet.Field.Radial.System μ Δ')
    (hc : (joint hν S p μ c).NeBot) (hm : 0 < m)
    (hready : ∀ᶠ L in joint hν S p μ c, Tag.Ready ν (1/2) 2 g m z t L)
    (ha : Adapted f R ρ) (hi : Invariant ψ) (hg : Arranged g)
    (hw : let K := Lookup.channel ψ f g m z U
      ∃ a : ℝ, 0 < a ∧ a < 1/2 ∧ Letter.Packet.Field.Margin K a) :
    let K := Lookup.channel ψ f g m z U
    ∃ v : Depth.Radial.Magnetic.Spin.Source μ Δ' m (A × Tag.Bits),
      v.K = K ∧ v.U.letter = bits ρ ∧
      Letter.Packet.Field.Marked μ v.W ψ e.val (freq * (c.val / gain μ)) τ ∧
      ∀ L B x, Tendsto (fun n => entries (letters hν S h ψ freq g m z t U L n) B x)
        (axis ν S p μ m L) (𝓝 (entries v.q B x)) := by
  intro K
  have hsteps (k : ℕ) : ∀ᶠ L in joint hν S p μ c,
      Tag.Ready ν (1/2) 2 g m z t ((combine m)^[k] L) :=
    (Tagged.revisit hν hS hp hμ s.covariance hc m k).eventually hready
  obtain ⟨T, v, hv, hT, haxis⟩ := u.stationary hp hμ s.covariance hc hm hready
  obtain ⟨a, ha₀, ha₁, hmargin⟩ := hw
  obtain ⟨W, hW, happroach⟩ := Letter.Packet.Field.realize
    (Recovery.Layer.Match.Sphere.conformal_map s.covariance c.val) (Lookup.interior ψ f g m z U)
    hv ha₀ ha₁ hmargin (Tagged.tight h freq hψ)
    (summable u hp hμ s.covariance hc hsteps) hT
  have hclose := Symmetry.close hν hS hp hμ s.covariance hc hψ
    (Symmetry.fixed_match u hsteps) happroach
  have hmark := Letter.Packet.Field.marked s.positive h
    (hclose.trans ((min_le_right d (min τ δ)).trans (min_le_left τ δ)))
  obtain ⟨_,C,hsite,hletter⟩ := Symmetry.identify hν hS hp hμ s.covariance hc h hψ ha hi hg hU
    (fun k => (Symmetry.fixed_match u hsteps k).mono fun _ hx => hx.mono (min_le_left _ _)) hv hT
  have hperm : C.letter = bits ρ := MonoidHom.ext hletter
  have horth : Interaction.OrthogonalLaw (normalizedLaw μ) :=
    Thermal.Infrared.Wedge.Kernel.scaled_orthogonal
      (Equator.Rigid.cluster_orthogonal hν hS hμ) (gain μ)
  have hequiv := Symmetry.actual ha hi hg hU hν hS hμ s.covariance happroach
  rw [← hperm] at hequiv
  let V : Depth.Radial.Magnetic.Spin.Source μ Δ' m (A × Tag.Bits) :=
    ⟨K, v, C, hsite, Letter.Packet.Field.rebase μ c W, a, s, horth,
      hW.rebase s.positive, hequiv.rebase s.positive⟩
  exact ⟨V, rfl, hperm, hmark, haxis⟩

theorem source_at (u : Rule hν hS h hψ freq δ τ g m z t U)
    (hU : Approximation (Normalize.table ↥(box N) t (Tag.channel e R freq)) B H χ U)
    (hp : p ≠ 0)
    (hμ : μ ∈ clusterLaws ν S p) (hw : Equator.Rigid.Measured ν S p) (hm : 0 < m)
    (hready : ∀ᶠ L in approach ν S p μ, Tag.Ready ν (1/2) 2 g m z t L)
    (ha : Adapted f R ρ) (hi : Invariant ψ) (hg : Arranged g)
    (hmargin : let K := Lookup.channel ψ f g m z U
      ∃ a : ℝ, 0 < a ∧ a < 1/2 ∧ Letter.Packet.Field.Margin K a) :
    let K := Lookup.channel ψ f g m z U
    ∃ (c : Spacing) (v : Depth.Radial.Magnetic.Spin.Source μ (Equator.Law.dimension p μ) m
      (A × Tag.Bits)), (joint hν S p μ c).NeBot ∧
      v.K = K ∧ v.U.letter = bits ρ ∧
      Letter.Packet.Field.Marked μ v.W ψ e.val (freq * (c.val / gain μ)) τ ∧
      ∀ L B x, Tendsto (fun n => entries (letters hν S h ψ freq g m z t U L n) B x)
        (axis ν S p μ m L) (𝓝 (entries v.q B x)) := by
  obtain ⟨c, hc⟩ := joint_neBot hν hS hp hμ
  rw [← joint_eq hν hS hp hμ hc] at hready
  obtain ⟨v, hv⟩ := source u hU hp hμ (Letter.Packet.Field.Radial.of_measured hν hS hp hw hμ)
    hc hm hready ha hi hg hmargin
  exact ⟨c, v, hc, hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup
end
