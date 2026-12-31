module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register.Size
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum.Support
import Mathlib.Tactic.Push

/-! A parent connection is computed by touching the selected titles.
Use the existing gas of occupied sets for the exact decomposition
and identify its connected subsets with connected site unions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register

open Finset
open Precision.Count (Connected)
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos)
open scoped Classical

variable {X Y Z : Finset Site} {x y z : Site} {H r u δ : ℝ} {m k n : ℕ}
    {D E : Finset (Finset Site)}

open Reference (Gas)
open Translation.Vacuum (touch apart_touch)

def lattice (H : ℝ) : Gas Site where
  clash x y := x = y ∨ ‖x-y‖ ≤ H
  self x := .inl rfl
  symm := by
    intro x y h
    exact h.imp Eq.symm fun he => (norm_sub_rev _ _).trans_le he

theorem connected (h : Connected H X) : (lattice H).Connected X := by
  refine ⟨h.1,fun U V hu hv hh ha => ?_⟩
  obtain ⟨i,hi,j,hj,hij⟩ := h.2 _ _ hu hv (hh.trans (by ext; simp))
  exact ha i hi j hj (.inr hij)

theorem apart_iff (hH : 0 ≤ H) :
    (lattice H).Apart X Y ↔ ∀ x ∈ X, ∀ y ∈ Y, H < ‖x-y‖ := by
  constructor
  · intro he i hi j hj
    exact lt_of_not_ge (fun hh => he i hi j hj (.inr hh))
  intro he i hi j hj hij
  have hh := he i hi j hj
  rcases hij with rfl|ha
  · rw [sub_self,norm_zero] at hh
    exact hh.not_ge hH
  exact hh.not_ge ha

theorem contact_iff (hH : 0 ≤ H) :
    ¬(lattice H).Apart X Y ↔ ∃ x ∈ X, ∃ y ∈ Y, ‖x-y‖ ≤ H := by
  rw [apart_iff hH]
  push Not
  rfl

variable {I : Type} {G : Gas I} {S : Finset I} {f : I → Finset Site}

theorem contact_of_union (h : Connected H (S.biUnion f)) (hf : ∀ i ∈ S, (f i).Nonempty) :
    (touch (lattice H) f).Connected S := by
  obtain ⟨x,hx⟩ := h.1
  obtain ⟨i,hi,_⟩ := mem_biUnion.mp hx
  refine ⟨⟨_,hi⟩,fun U V hu hv hh ha => ?_⟩
  subst S
  obtain ⟨i,hi⟩ := hu
  obtain ⟨j,hj⟩ := hv
  obtain ⟨x,hx⟩ := hf i (mem_union_left V hi)
  obtain ⟨y,hy⟩ := hf j (mem_union_right U hj)
  obtain ⟨a,ha',b,hb,he⟩ := h.2 (U.biUnion f) (V.biUnion f)
    ⟨x,mem_biUnion.mpr ⟨i,hi,hx⟩⟩ ⟨y,mem_biUnion.mpr ⟨j,hj,hy⟩⟩
    (by rw [union_biUnion])
  obtain ⟨p,hp,hpa⟩ := mem_biUnion.mp ha'
  obtain ⟨q,hq,hqb⟩ := mem_biUnion.mp hb
  exact ha p hp q hq (.inr (fun hh => hh _ hpa _ hqb (.inr he)))

theorem union_of_contact (h : G.Connected S) (hf : ∀ i ∈ S, Connected H (f i))
    (he : ∀ i ∈ S, ∀ j ∈ S, G.clash i j → ∃ x ∈ f i, ∃ y ∈ f j, ‖x-y‖ ≤ H) :
    Connected H (S.biUnion f) := by
  obtain ⟨i,hi⟩ := h.1
  obtain ⟨x,hx⟩ := (hf _ hi).1
  refine ⟨⟨x,mem_biUnion.mpr ⟨_,hi,hx⟩⟩,?_⟩
  intro U V hu hv hh
  by_contra hn
  have sub (i) (hi : i ∈ S) : f i ⊆ U ∪ V := hh ▸ subset_biUnion_of_mem f hi
  have inside (i) (hi : i ∈ S) : f i ⊆ U ∨ f i ⊆ V := by
    by_contra hab
    obtain ⟨a,ha,ha'⟩ := not_subset.mp (not_or.mp hab).1
    obtain ⟨b,hb,hb'⟩ := not_subset.mp (not_or.mp hab).2
    obtain ⟨j,hj,k,hk,hd⟩ := (hf _ hi).cross
      ⟨b,mem_inter.mpr ⟨hb,(mem_union.mp (sub i hi hb)).resolve_right hb'⟩⟩
      ⟨a,mem_inter.mpr ⟨ha,(mem_union.mp (sub i hi ha)).resolve_left ha'⟩⟩ (sub _ hi)
    exact hn ⟨_,(mem_inter.mp hj).2,_,(mem_inter.mp hk).2,hd⟩
  let side := fun T : Finset Site => S.filter (fun i => f i ⊆ T)
  have no (x) (hx : x ∈ U) (hx' : x ∈ V) : False := by
    obtain ⟨a,ha,b,hb,hd⟩ := he i hi i hi (G.self i)
    exact hn ⟨x,hx,x,hx',by rw [sub_self,norm_zero]; exact (norm_nonneg _).trans hd⟩
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := hv
  obtain ⟨p,hp,hpa⟩ := mem_biUnion.mp (hh.symm ▸ mem_union_left V ha : a ∈ S.biUnion f)
  obtain ⟨q,hq,hqb⟩ := mem_biUnion.mp (hh.symm ▸ mem_union_right U hb : b ∈ S.biUnion f)
  have h₁ : p ∈ side U := mem_filter.mpr ⟨hp,(inside p hp).resolve_right (fun z => no a ha (z hpa))⟩
  have h₂ : q ∈ side V := mem_filter.mpr ⟨hq,(inside q hq).resolve_left (fun z => no b (z hqb) hb)⟩
  refine h.2 (side U) (side V) ⟨p,h₁⟩ ⟨q,h₂⟩ ?_ ?_
  · ext z
    simp only [side,mem_union,mem_filter]
    exact ⟨fun hz => (inside z hz).imp (And.intro hz) (And.intro hz),
      fun hz => hz.elim And.left And.left⟩
  intro j hj k hk hjk
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  obtain ⟨hk,hk'⟩ := mem_filter.mp hk
  obtain ⟨a,ha,b,hb,hd⟩ := he j hj k hk hjk
  exact hn ⟨a,hj' ha,b,hk' hb,hd⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register
end
