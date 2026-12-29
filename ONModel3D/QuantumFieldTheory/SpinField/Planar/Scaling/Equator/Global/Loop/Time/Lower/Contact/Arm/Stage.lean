module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Arm.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Scale.Platform
public import UniqueCFT.Conformal.Pressure.Variation.PhysicalPrice
public import UniqueCFT.Conformal.Pressure.Variation.Passage
public import UniqueCFT.Conformal.Pressure.Variation.Changes
public import UniqueCFT.Entropy.Pulse.ThinRange
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Scale.Thick
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Scale.Roof
import UniqueCFT.Conformal.Pressure.Variation.Pairing
import UniqueCFT.Conformal.Pressure.Variation.Narrow

/-! Intermediate stage algebras and matched changes on the physical unit net. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Scale

open Set UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.Pulse
open UniqueCFT.Entropy UniqueCFT.Entropy.Pulse UniqueCFT.Entropy.Pulse.Variation
open UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.PulseWord UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Modular.Inclusion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] {G : Ground H} {K : Kinematics G} {h τ k : ℝ}

/-- The same cap, path tests, and affine price apply to both placements
of a marked step. -/
theorem actual_stages (D : CutData K.system) (p : Capped.PlatformData D G.vacuum)
    (ht : ThinRange G.vacuum (planeNet G.net)) (hs : TypeI.LocalSplit (planeNet G.net))
    (hc : CircleCover (planeNet G.net) 1) (v : Vacuum G.vacuum)
    (V : RailMotion G.net G.vacuum 1) (d : RailSchedule G.net G.vacuum 1)
    (σ : Speed 1 h τ k) (c : DiskSeam (V.frames K.system h τ k) 1)
    (hf : FiniteArm.FiniteContact G.net G.vacuum 1) (hg : Gluing G.net 1 h τ k)
    (hd : TubeDuality G.net σ) (hgood : ∀ w, GoodTube (planeNet G.net) 1 (duration h w))
    (hlocal : Pressure.Budget.LocalTest G (2*1)) :
    Stages c V σ d v := by
  have thickDual : TypeI.ThickDual (planeNet G.net) :=
    thick_of_outer p.planar p.horizontal p.outer
  have splitAnnulus : TypeI.AnnularSplit (planeNet G.net) := TypeI.annularSplit hs thickDual
  have capSeams (w : Path) : CapSeams G.net (2*1) (duration h w) :=
    p.cap_seams splitAnnulus hc
  have capDual : CappedAll G.net 1 h := fun w _ hi =>
    p.duality d v (spatialRepresents v.unit) (capSeams w) (hgood w) hi
  have rejoin : Rejoins c V σ :=
    rejoins p.propagate hc d.local_net hg capDual c V σ
  have pathTests :=
    path_tests (S := K.system) p.unit G.locality p.planar p.rigid p.horizontal p.propagate σ
  have prices : SidePrices K v c V σ :=
    side_prices D v c V σ d hlocal pathTests hg
  have segments' : Segments rejoin d v :=
    segments (d := rejoin) p.propagate hc hg capDual hd hf (spatialRepresents v.unit)
      (prices.finiteMoves D rejoin d)
  have thin : ThinPlane G := ⟨p.unit,p.planar,removable p.rigid p.horizontal,p.outer,ht⟩
  have tests {W : Set Point} (ho : IsOpen W) (f : Slice) (hW : f.StableOn W) :
      Nonempty (CompactTests G.net W) :=
    slice_tests (S := K.system) p.unit G.locality p.planar p.rigid p.horizontal p.propagate ho f hW
  have affine : AffinePrices G := fun hg' hf' =>
    thin.affine D v p.horizontal p.rigid p.propagate tests p.cost hg' hf'
  have pair : Paired G.net G.vacuum σ :=
    paired D v thin p.cost affine p.horizontal p.rigid p.propagate tests hs thickDual
      capSeams rejoin d segments'
  have narrow : NarrowOpenings rejoin d v :=
    narrow_of_paired D rejoin d v segments' affine p.horizontal p.rigid p.propagate pair
  have opening : Openings rejoin d v :=
    openings_of_narrow (d := rejoin) D prices segments' hf hg hd narrow
  intro left right he
  exact stages_of_openings (d := rejoin) D prices opening segments' he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Scale
end
