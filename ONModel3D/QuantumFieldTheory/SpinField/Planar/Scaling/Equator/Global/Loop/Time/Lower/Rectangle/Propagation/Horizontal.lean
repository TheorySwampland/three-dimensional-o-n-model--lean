module

public import UniqueCFT.Entropy.Pulse.FlatSeam
public import UniqueCFT.Geometry.Pulse.ShiftRegion
public import UniqueCFT.Geometry.Pulse.SlicePropagation

/-! Translation covariance turns horizontal seam removal into
propagation from the causal shadow on any spacelike time slice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Scale

open Set Metric UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.Pulse UniqueCFT.Entropy.Pulse

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem propagates_of_horizontal {N : Net H} {T : Translation H}
    (hT : T.Covariant N.alg) (hh : HorizontalRemoval N) : Propagates N := by
  intro f U V hU hV hshadow
  have hHorizontal : FromHorizontal (N.localRegion (N.alg V)) := by
    intro p t hbase
    let a := timeVector t
    let A := plane ⁻¹' N.localRegion (N.alg (shifted a V))
    have hA : IsOpen A := (N.isOpen_localRegion _).preimage continuous_plane
    have hp : p - a ∈ develop A := by
      change shadow (p - timeVector t) ⊆ A
      rw [shadow,position_sub_vector,time_sub_vector]
      intro z hz
      change plane z ∈ N.localRegion (N.alg (shifted a V))
      rw [hT.localRegion_shifted]
      exact hbase z hz
    have hDevelopment : N.alg (develop A) ≤ N.alg (shifted a V) :=
      hh 0 A _ hA fun _ hz _ => hz
    have hpLocal := N.mem_localRegion_of_open (N.alg (shifted a V))
      (isOpen_develop hA) hDevelopment hp
    rw [hT.localRegion_shifted] at hpLocal
    change p - a + a ∈ N.localRegion (N.alg V) at hpLocal
    simpa only [sub_add_cancel] using hpLocal
  apply (N.localRegion_iff (N.alg V) hU).mp
  intro p hp
  refine hHorizontal.propagate (N.isOpen_localRegion (N.alg V)) f ?_
  intro q hq hc
  exact ⟨V,hV,hshadow p hp q hq hc,le_rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Scale
end
