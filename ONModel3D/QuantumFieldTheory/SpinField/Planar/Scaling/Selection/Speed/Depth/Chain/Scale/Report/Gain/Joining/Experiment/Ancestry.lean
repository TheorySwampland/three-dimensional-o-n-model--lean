module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Target

/-! Restricting a closed subtree to the retained coordinates preserves
exactly the ancestor relation. Unobserved lower cells need no spatial names. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter
open Joining.Shield.Frontier.Letter.Physical (daughter Closed)
open Joining.Shield.Layer (Target Mask Below)
open Stress.Fixed.Construction.Mesh.Root.Block (index tile mem_tile index_mem)
open Recovery.Layer.Band.Tree (child child_mem extent combine grid child_child offset index_iff)
open scoped Classical

variable {m i k n N : ℕ} {L R : Layout m} {z : Site}

namespace Extends

variable (h : Extends L R k)

theorem source_level (u : L.Index) : R.level (h.source u) = k+1+L.level u := by
  cases u <;> rfl

theorem source_daughter (z : ↥L.nodes) (d : ↥(box m)) :
    h.source (daughter L z d) = daughter R (h.embed z) d := by
  rcases z with ⟨⟨_|i,x⟩,hx⟩
  · rfl
  exact congrArg Sum.inr (Subtype.ext (Prod.ext rfl (h.child i x hx d).symm))

theorem source_injective (hl : R.Separate) : Function.Injective h.source := by
  intro x y he
  have ht := congrArg R.level he
  rw [h.source_level,h.source_level] at ht
  have hd := Nat.add_left_cancel ht
  cases x <;> cases y
  · rename_i x y
    have h₀ (v : ↥L.leaf) : (k+1,v.val) ∈ R.nodes := h.node 0 _ ((L.base _).mpr v.property)
    have hg : R.down k x.1.val x.2 = R.down k y.1.val y.2 :=
      congrArg Prod.snd (congrArg Subtype.val (Sum.inr.inj he))
    have hc := hl k _ _ (h₀ x.1) (h₀ y.1) _ _ hg
    exact congrArg Sum.inl (Prod.ext (Subtype.ext hc.1) hc.2)
  · exact Nat.noConfusion hd
  · exact Nat.noConfusion hd
  exact congrArg Sum.inr (h.injective (Sum.inr.inj he))

def enlarge (S : Finset L.Index) : Finset R.Index :=
  S.image h.source ∪ univ.filter fun i => R.level i ≤ k

theorem enlarge_closed {S : Finset L.Index} (hs : Closed S) : Closed (h.enlarge S) := by
  intro z hz d
  rcases mem_union.mp hz with hm|hl
  · obtain ⟨u,hu,he⟩ := mem_image.mp hm
    cases u with
    | inl p =>
      refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _,?_⟩)
      have ht := h.source_level (.inl p)
      rw [he] at ht
      change z.val.1+1 = k+1+0 at ht
      rw [R.daughter_level]
      omega
    | inr p =>
      have hw : h.embed p = z := Sum.inr.inj he
      exact mem_union_left _ (mem_image.mpr
        ⟨_,hs p hu d,by rw [h.source_daughter,hw]⟩)
  refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _,?_⟩)
  rw [R.daughter_level]
  exact (Nat.le_succ _).trans (mem_filter.mp hl).2

theorem below (hl : R.Separate) (u v : L.Index) :
    Below R (h.source u) (h.source v) ↔ Below L u v := by
  constructor
  · intro hb S hs hu
    have hv := hb _ (h.enlarge_closed hs) (mem_union_left _ (mem_image_of_mem _ hu))
    rcases mem_union.mp hv with hm|hm
    · obtain ⟨w,hw,he⟩ := mem_image.mp hm
      exact (h.source_injective hl he) ▸ hw
    have ht := (mem_filter.mp hm).2
    rw [h.source_level] at ht
    omega
  intro hb S hs hu
  refine (h.mem_select _ _).mp (hb _ ?_ ((h.mem_select _ _).mpr hu))
  intro z hz d
  rw [h.mem_select,h.source_daughter]
  exact hs _ ((h.mem_select _ _).mp hz) _

end Extends

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
