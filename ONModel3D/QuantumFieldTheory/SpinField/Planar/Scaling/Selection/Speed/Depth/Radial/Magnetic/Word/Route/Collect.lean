module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route.Read

/-! Append each group of fine sites to the already sampled parent output. Disjoint rims keep all earlier groups exterior. -/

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

open Magnetic.Word.Cluster (clear cover)

variable {s : Finset Cell}

theorem start_ring (hs : K.support S ⊆ V) (F : Kernel (↥S → A) I)
    (ht : T ⊆ V) (he : T = ∅) :
    Post (advance K F) (retain (draw hs F) (project ht)) := by
  subst T
  apply post_map (fun i => (i,fun v => False.elim (notMem_empty _ v.property)))
  intro x f
  rw [retain_sum]
  refine sum_congr rfl fun i _ => ?_
  exact congrArg (fun z => (draw hs F).mass (fun v => x v.val) i * f (i,z))
    (Subsingleton.elim _ _)

theorem collect [Nonempty A] (hc : Meet.Mixing.Interior K)
    (hs : K.support S ⊆ V) {F : Kernel (↥S → A) I}
    (hb : Support B j i V) (prior : Path K B j n (i+1) F)
    (hp : ∀ a ∈ s, Place m B j h a)
    (hf : ∀ a ∈ s, ∃ ha : a.rim h ⊆ S, ∃ π, Shows F ha π)
    (hc₀ : clear h s) (ht : T ⊆ V) (hc₁ : T.image (Block.index 0 m) ⊆ cover s) :
    Path K B j (n+2+3*s.card) i (retain (draw hs F) (project ht)) := by
  induction s using Finset.induction_on generalizing T with
  | empty =>
    have he : T = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
      have hu := hc₁ (mem_image_of_mem _ hx)
      obtain ⟨a,ha,_⟩ := mem_biUnion.mp hu
      exact notMem_empty _ ha
    rw [card_empty,mul_zero,add_zero]
    exact Path.post hb (start_ring hs F ht he) (Path.step ⟨hb.1,hs.trans hb.2⟩ prior)
  | @insert a s ha ih =>
    let U := T.filter (fun v => Block.index 0 m v ∈ a.core)
    let W := T.filter (fun v => Block.index 0 m v ∉ a.core)
    have hu : U ⊆ V := (filter_subset _ _).trans ht
    have hw : W ⊆ V := (filter_subset _ _).trans ht
    have hw₀ : W.image (Block.index 0 m) ⊆ cover s := by
      intro x hx
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb,hy⟩ := mem_biUnion.mp (hc₁ (mem_image_of_mem _ (mem_filter.mp hv).1))
      rcases mem_insert.mp hb with rfl|hb
      · exact False.elim ((mem_filter.mp hv).2 hy)
      exact mem_biUnion.mpr ⟨b,hb,hy⟩
    have he : T ⊆ W ∪ U := by
      intro v hv
      by_cases h : Block.index 0 m v ∈ a.core
      · exact mem_union_right _ (mem_filter.mpr ⟨hv,h⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨hv,h⟩)
    have hout : ∀ v ∈ W, Block.index 0 m v ∉ a.rim h := by
      intro v hv hy
      obtain ⟨b,hb,hb'⟩ := mem_biUnion.mp (hw₀ (mem_image_of_mem _ hv))
      exact disjoint_left.mp (hc₀ a (mem_insert_self ..) b (mem_insert_of_mem hb)
        (by rintro rfl; exact ha hb)) hy (b.core_subset h hb')
    have he₀ := ih (fun b hb => hp b (mem_insert_of_mem hb))
      (fun b hb => hf b (mem_insert_of_mem hb))
      (fun b hb c hc => hc₀ b (mem_insert_of_mem hb) c (mem_insert_of_mem hc)) hw hw₀
    obtain ⟨_,_,hf₀⟩ := hf a (mem_insert_self ..)
    rw [card_insert_of_notMem ha,mul_add,mul_one,← add_assoc]
    exact read hc hs hf₀ (hp a (mem_insert_self ..)) hw hu ht he hout
      (fun _ hv => (mem_filter.mp hv).2) he₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Route
end
