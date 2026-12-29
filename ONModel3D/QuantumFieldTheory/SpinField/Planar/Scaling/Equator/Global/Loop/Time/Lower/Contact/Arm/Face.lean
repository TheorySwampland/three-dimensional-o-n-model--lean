module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Arm.Seam
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Arm.Patch
public import UniqueCFT.Geometry.Pulse.FlatIntersection

/-! Interior matrix approximation and removable intersections of flat faces. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Scale

open Set Metric UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse
open UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.Pulse
open UniqueCFT.Entropy.PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S : System H}

/-- A flat face can be approximated by matrices in a bounded open
neighborhood in its own inertial frame. -/
theorem face_matrix (hm : PlanarLocal (planeNet S.net)) (hh : HorizontalRemoval S.net)
    (g : Slice) (I : Finset Flat) (a : Flat) (ha : ‖a.linear‖ < 1) {V : Set Point}
    (ho : IsOpen V) (hk : IsCompact (closure V)) :
    Approximable (S.net.alg (Flat.patch g I a V (a.frame ha))) := by
  exact patch_matrix hm hh g I a (a.frame ha) (a.motion S) (a.covariant ha S)
    (a.frame_graph ha) ho hk

/-- The compact truncation of a flat intersection retains the affine
equation of the intersection in its first frame. -/
theorem flat_intersection (S : System H) {a b : Flat} (ha : ‖a.linear‖ < 1) (hne : b ≠ a)
    {K : Set Point} (hk : IsCompact K) : Nonempty (AffineSeam S.net (a.graph ∩ b.graph ∩ K)) := by
  obtain ⟨x,y,c,hn,he⟩ := Flat.affine_section ha hne
  refine ⟨⟨(a.graph_closed.inter b.graph_closed).inter hk.isClosed,a.frame ha,a.motion S,
    a.covariant ha S,?_,?_,x,y,c,hn,fun z hz => (he z).mp hz.1.2⟩⟩
  · exact fun z w h => (a.frame_spacelike ha _ _).mpr ((spacelike_plane z w).mpr h)
  rw [a.frame_graph ha]
  exact inter_subset_left.trans inter_subset_left

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Scale
end
