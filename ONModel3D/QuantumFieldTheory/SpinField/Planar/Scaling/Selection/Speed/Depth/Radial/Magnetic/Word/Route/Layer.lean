module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route.Collect

/-! Implement one stage by a block step, one read per disjoint padded cell, and the original randomization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route

open Critical Reference Finset
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Meet.Reading (project)
open Magnetic.Word.Cluster (Cell)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (add triple)
open Magnetic.Word.Trace (Post Near Path Support advance)
open Magnetic.Word.Track (report Sides)
open Magnetic.Word.Survey (Sensed privateLaw)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {m h B j n : ℕ}
    {K : Channel (width m) A} {S T U V : Finset Site} {a : Cell} {i : ℤ}

open Magnetic.Word.Survey.History (Stage)
open Magnetic.Word.Cluster (rings cover Covering)

variable {b r : ℕ} {F : (↥S → A) → I → ℝ} {s t : Finset Cell}

set_option maxHeartbeats 1800000 in
theorem layer [Nonempty A] (hc : Meet.Mixing.Interior K)
    (hF : Sensed K b (n+1) F) (d : Stage K b n F)
    (ht : Covering m h s (d.retained.image (Block.index 0 m)) t)
    (hs : S ∪ rings h s ⊆ V) (hv : K.support (d.hidden ∪ rings h t) ⊆ V)
    (hb : Support B j i V) (hp : ∀ a ∈ t, Place m B j h a)
    (prior : let _ := d.finite
      Path K B j r (i+1) (packed (kernel d.sensed) (rings h t))) :
    Path K B j (r+2+3*t.card+1) i (packed (kernel hF) (rings h s)) := by
  let _ := d.finite
  let P := packed (kernel d.sensed) (rings h t)
  have hr (a) (ha : a ∈ t) : a.rim h ⊆ rings h t :=
    subset_biUnion_of_mem (Cell.rim h) ha
  have hf (a) (ha : a ∈ t) :
      ∃ h₀ : a.rim h ⊆ d.hidden ∪ rings h t, ∃ π, Shows P h₀ π :=
    ⟨_,_,packed_shows (kernel d.sensed) (hr a ha)⟩
  have hu : d.retained ∪ rings h s ⊆ V :=
    (union_subset_union d.inside (Subset.refl _)).trans hs
  have he : (d.retained ∪ rings h s).image (Block.index 0 m) ⊆ cover t := by
    rw [image_union,union_comm]
    exact ht.covers
  have h₀ := collect hc hv hb prior hp hf ht.clear hu he
  let f : d.out → Kernel (↥d.retained → A) I :=
    fun y => ⟨d.read y,(d.law y).1,(d.law y).2⟩
  exact Path.post ⟨hb.1,hs.trans hb.2⟩
    (project_layer d.covers d.inside hv hu (kernel hF) (kernel d.sensed) f d.value) h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route
end
