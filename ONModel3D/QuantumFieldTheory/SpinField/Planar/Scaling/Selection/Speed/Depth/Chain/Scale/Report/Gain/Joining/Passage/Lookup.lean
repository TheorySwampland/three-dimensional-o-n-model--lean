module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Axis

/-! The two global comparisons have a common opening and detector.
The routing threshold is chosen before the lookup alphabet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Run

open Filter Finset MeasureTheory Reference Stress
open Critical Stress.Fixed Stress.Fixed.Construction Meet
open NonGaussian (betaChi)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Recovery.Letter.Restart.Symmetry (Group3 bits Adapted Invariant Arranged)
open Selection.Letter.Packet.Field.Symmetry (Compatible)
open Selection.Network.Height.Window (readings synth inner outer)
open Selection.Network.Eliminate (low)
open Selection.Letter.Packet.Field Selection.Letter.Packet.Field.Plane.Vertex
open Selection.Letter.Packet.Field.Plane (chamber remote)
open Meet.Restart
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open Equator.Window.Prediction (gap)
open Equator.Rigid (normalizedLaw Measured)
open Selection.Network.Eliminate (sampleMesh)
open ContinuousLinearMap (adjoint)
open Selection.Letter.Period (StationaryCoordinates)
open Selection.Network.Height (Hidden half)
open Selection.Network.Eliminate.Origin (Middle)
open Equator.Rigid (Growth)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Contact (model_positive)
open Selection.Letter.Packet.Field.Annulus.Symmetry (fixedEigen_finite)
open Drive (Physical Exchange Builds Backing Responds)
open Recovery.Layer.Band.Tree (grouped)
open scoped Classical Topology RealInnerProductSpace

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ C D q : ℝ} {r₀ : Spacing}

open Joining.Passage (Advances Compares both_comparisons)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
theorem comparisons (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Measured ν S p) (hQ : Q ∈ clusterLaws ν S p) (hs : Pinned.Sealed ν)
    (hR : r₀.val < 1/4096) (hC : 0 ≤ C) (hD : 0 ≤ D) (hq : 3 < q)
    (hmid : Middle ν S p Q r₀ C) (hh : Hidden hν S p Q r₀ (2/r₀.val) q D) :
    ∃ δ₀ > (0:ℝ), ∃ ε₀ ∈ Set.Ioc (0:ℝ) δ₀, ∀ᶠ m in atTop,
      Comparisons hν hS p Q (Equator.Law.dimension p Q) m ε₀ δ₀ := by
  obtain ⟨δ₁,hd₁,hph⟩ := Balance.physical hν
  obtain ⟨δ₂,hd₂,hex⟩ := Balance.physical_exchange hν
  have sys := Radial.of_measured hν hS hp hw hQ
  obtain ⟨δ₃,hd₃,hlook⟩ := Reflect.Actual.lookup hν hS hp hQ sys hw hs
    hR hC hD hq hmid hh
  obtain ⟨ε₁,h₁,hop⟩ := Radial.Magnetic.Actual.Physical.operational hν hS hp hw hQ hR hC hD hq hmid hh
  obtain ⟨ε₂,h₂,htab⟩ := Drive.table hν hS hp hw hs
  obtain ⟨ε₃,h₃,hboth⟩ := both_comparisons hν
  let δ₀ := min (min δ₁ δ₂) δ₃
  have hd := lt_min (lt_min hd₁ hd₂) hd₃
  refine ⟨δ₀,hd,min (min ε₁ ε₂) (min ε₃ δ₀),
    ⟨lt_min (lt_min h₁ h₂) (lt_min h₃ hd),(min_le_right _ _).trans (min_le_right _ _)⟩,?_⟩
  filter_upwards [hop] with m hop
  intro A _ _ _ _ c ψ q₀ r n f R e ε d ξ θ δ τ η γ t h hψ φ g D B H χ
    hε hη u ha hi hg hD' hjoint v w he b su a L hacc y K hc P l η' hη' hε' hδ route hr' hv
  have := fixedEigen_finite v.system v.orthogonal 3
  have hm : 0 < m := (show 1 ≤ 2 by decide).trans u.wide
  have ht : l ≤ atTop := inf_le_left
  have hk : Compatible (bits φ) K := Lookup.Symmetry.kernel ha hi hg hD' _ _
  obtain ⟨J,⟨Y⟩⟩ :=
    hop (hε.trans ((min_le_left _ _).trans (min_le_left _ _))) hη u ha hi hg hD'
      hjoint v w he su a L hacc
  obtain ⟨κ₁,hκ₁,hk₁,hr⟩ := htab u.joint.rule hD' ha hi hk
    (hε.trans ((min_le_left _ _).trans (min_le_right _ _))) hm L
  obtain ⟨κ₂,hκ₂,_,href⟩ := hlook u ha hi hg hD' hη' hε' (hδ.trans (min_le_right _ _))
    route hr' L hacc hv
  obtain ⟨κ₃,hκ₃,hfloor⟩ := Lookup.Symmetry.uniform hD' ψ f g
  obtain ⟨κ₄,hκ₄,_,hrep⟩ := Table.reported u.joint.rule hD' hm L
  refine ⟨⟨J,⟨Y⟩⟩,hc,Drive.atLevel ν y P,min (min κ₁ κ₂) (min κ₃ κ₄),
    lt_min (lt_min hκ₁ hκ₂) (lt_min hκ₃ hκ₄),?_⟩
  intro κ hκ hκ' μ w₀ hw₀ hrw
  obtain ⟨hleft,hright⟩ := le_min_iff.mp hκ'
  obtain ⟨hk₀,hk₂⟩ := le_min_iff.mp hleft
  obtain ⟨hk₃,hk₄⟩ := le_min_iff.mp hright
  have hres : Reflect.Actual.Answers K (bits φ) route κ l y (Drive.atLevel ν y P) :=
    href hκ hk₂
  have hcert : ∀ᶠ i in l, Drive.ValidStep ν hc route κ η' (y i) (y (i+1)) := by
    apply Drive.valid_steps (P := P) ht hκ hk₄ hε' hrep
    filter_upwards [hacc,hv] with i hi hi' using ⟨ite_eq_left hi,hi'⟩
  have hd' : η' ≤ min δ₁ δ₂ := hδ.trans (min_le_left _ _)
  have hbase := hr hκ hk₀ hη' hε' (hd'.trans (min_le_left _ _)) hph
    route hr' l ht (hacc.and hv) μ
  have hq₀ := Table.available u.joint.rule hm L 0 hw₀ hrw ht hacc
  have ho : (0:Site) ∉ K.cell := by
    unfold K
    rw [← w.channel]
    exact v.omitted
  let := Y.finite
  obtain ⟨hmov,hstat⟩ := hboth w.channel w.action Y.builds Y.positive
    (hε.trans ((min_le_right _ _).trans (min_le_left _ _))) hq₀ ho hm hw₀ hrw ht
    hex hr' hk (hk₀.trans hk₁) (hd'.trans (min_le_right _ _)) hbase hres
  exact ⟨ht,hk₀.trans hk₁,fun x z => hk₃.trans (hfloor m _ x z),
    hr',hk,hcert,hq₀,hbase,hmov,hstat⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Run
end
