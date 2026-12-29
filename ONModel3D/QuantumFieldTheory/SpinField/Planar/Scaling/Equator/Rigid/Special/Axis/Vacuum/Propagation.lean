module

public import UniqueCFT.Entropy.Pulse.Propagation
public import UniqueCFT.Geometry.Pulse.ShiftRegion
public import UniqueCFT.Geometry.Pulse.SlicePropagation
public import UniqueCFT.Entropy.Notch.Level
public import UniqueCFT.Entropy.Pulse.Net

/-! Equal-time compatibility suffices for propagation. Applying it
to the maximal open region of an algebra fills its causal development
without any assumption on removal of seams. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vacuum

open Set UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.Pulse
open UniqueCFT.Entropy.Notch (Compatible)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_open Propagates)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {N : Net E} {T : Translation E}

theorem develop_local (hc : Compatible (planeNet N) N) (M : VonNeumannAlgebra E) :
    develop (plane ⁻¹' N.localRegion M) ⊆ N.localRegion M := by
  have ho := N.isOpen_localRegion M
  have ha := ho.preimage continuous_plane
  refine (N.localRegion_iff M (isOpen_develop ha)).mpr ?_
  rw [← planeNet_open N ha]
  exact (hc ha ho (image_preimage_subset _ _)).trans (N.localRegion_le M)

theorem propagates (ht : T.Covariant N.alg) (hc : Compatible (planeNet N) N) :
    Propagates N := by
  intro f U V hu hv h
  have hh : FromHorizontal (N.localRegion (N.alg V)) := by
    intro p t hb
    let a := timeVector t
    have hp : p - a ∈ develop (plane ⁻¹' N.localRegion (N.alg (shifted a V))) := by
      intro z hz
      rw [shadow,show a = timeVector t from rfl,position_sub_vector,time_sub_vector] at hz
      rw [mem_preimage,ht.localRegion_shifted]
      exact hb z hz
    have hq := develop_local hc _ hp
    rw [ht.localRegion_shifted] at hq
    change p - a + a ∈ N.localRegion (N.alg V) at hq
    rwa [sub_add_cancel] at hq
  apply (N.localRegion_iff _ hu).mp
  intro p hp
  exact hh.propagate (N.isOpen_localRegion _) f
    (fun q hq hs => (N.localRegion_iff _ hv).mpr le_rfl (h p hp q hq hs))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vacuum
