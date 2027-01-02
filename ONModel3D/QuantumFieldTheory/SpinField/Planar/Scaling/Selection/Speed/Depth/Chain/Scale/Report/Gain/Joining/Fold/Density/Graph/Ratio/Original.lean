module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Dynamic.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree.Plain
import Mathlib.Tactic.Linarith

/-! Recover every original magnetic atom of a diagram with no walls. The ordered drawing and the physical list have the same multiset of marked legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Ratio

open Critical Network Network.Flow Finset
open Network.Flow.Mark (Book Leg)
open QFTInfra.Foundation (Point radius)
open Magnetic.Word.Geometry (Ready Allowed scene)
open Contact (Words)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {b : Book κ} {t : F.Tone}
    {v : Flow.Family} {a d : Spacing} {s j k n m : ℕ} {ε : ℝ}

def atoms (t : F.Tone) : Words t :=
  (univ : Finset (Diagram.Leg (Contact.form t))).val.map Sum.inl

def pins (v : Flow.Family) := (univ : Finset (Fin v.1)).val.map fun i => (v.2 i).pin

theorem allowed (hp : Plain t.val.val) (z : Cut.Atom (Contact.form t)) : Allowed z := by
  rcases z with i|⟨i,_⟩
  · exact True.intro
  exact (pick_chained (kinds t.val.val) i (hp _)).elim

theorem labels (b : Book κ) (hp : Plain t.val.val) :
    (atoms t).map (b.labels F.ratio (scene t)) = pins t.val.val := by
  let S := single (kinds t.val.val)
  have h₁ : univ.map (pick S).toEmbedding = univ := by
    rw [map_eq_image]
    have h₂ : univ.image (pick S) = S := S.image_orderEmbOfFin_univ rfl
    exact h₂.trans (eq_univ_of_forall fun i => mem_filter.mpr ⟨mem_univ _,hp i⟩)
  have h₀ : univ.val.map (pick S) = (univ : Finset (Fin t.val.val.1)).val :=
    congrArg Finset.val h₁
  rw [atoms,Multiset.map_map,pins,← h₀,Multiset.map_map]
  rfl

theorem atom_count (hp : Plain t.val.val) : (atoms t).card = t.val.val.1 := by
  let S := single (kinds t.val.val)
  have h : S = univ := eq_univ_of_forall fun i => mem_filter.mpr ⟨mem_univ _,hp i⟩
  rw [atoms,Multiset.card_map,← Finset.card_def,card_univ]
  change Fintype.card (Fin S.card) = _
  rw [Fintype.card_fin,h,card_univ,Fintype.card_fin]

theorem apart (hf : Fit F) (hp : Plain t.val.val)
    (i k : Fin t.val.val.1) (h : i ≠ k) :
    F.protect*(t.val.val.2 i).pin.2.1.val + F.protect*(t.val.val.2 k).pin.2.1.val <
      radius ((t.val.val.2 i).pin.1 - (t.val.val.2 k).pin.1) := by
  have hi : t.val.val.2 i ∈ Flow.Mark.Tree.nodes t.val.val :=
    Flow.Mark.Tree.mem_nodes.mpr ⟨i,rfl⟩
  have hk : t.val.val.2 k ∈ Flow.Mark.Tree.nodes t.val.val :=
    Flow.Mark.Tree.mem_nodes.mpr ⟨k,rfl⟩
  have he : Flow.Apart F.protect F.ratio.val (t.val.val.2 i) (t.val.val.2 k) :=
    (t.val.property.1 h).resolve_right (not_or.mpr
      ⟨Flow.Mark.Tree.no_inside hf.one F.ratio_ge hp _ _ hk,
        Flow.Mark.Tree.no_inside hf.one F.ratio_ge hp _ _ hi⟩)
  obtain ⟨u,hu⟩ := Flow.Mark.Tree.plain_nodes hp hi
  obtain ⟨w,hw⟩ := Flow.Mark.Tree.plain_nodes hp hk
  rw [hu,hw] at he ⊢
  exact he

theorem safe (hf : Fit F) (hp : Plain t.val.val) (hε : ε ≤ F.protect) :
    Magnetic.Word.Geometry.Safe F.ratio.val ε (scene t) (atoms t) := by
  refine ⟨fun z _ => allowed hp z,Multiset.Nodup.map Sum.inl_injective (nodup _),?_⟩
  intro u hu v hv hn
  obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hu
  obtain ⟨k,_,rfl⟩ := Multiset.mem_map.mp hv
  let S := single (kinds t.val.val)
  have h₀ := apart hf hp (pick S i) (pick S k)
    ((pick S).injective.ne (fun he => hn (congrArg Sum.inl he)))
  change ε*((t.val.val.2 (pick S i)).pin.2.1.val + (t.val.val.2 (pick S k)).pin.2.1.val) < _
  refine lt_of_le_of_lt ?_ h₀
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_right hε
    (add_nonneg (t.val.val.2 (pick S i)).pin.2.1.property.le
      (t.val.val.2 (pick S k)).pin.2.1.property.le)

theorem ready (hf : Fit F) (hε : ε ≤ F.protect) :
    ∃ D ≥ (1:ℝ), ∀ t : F.Tone, Plain t.val.val → ∀ j ≥ Meet.Weight.start D (F.size t),
      t.val.val.1 ≤ j → Ready ε t j (atoms t) := by
  obtain ⟨D,hD,h⟩ := Magnetic.Word.Geometry.third F
  refine ⟨D,hD,fun t hp j hj hn => ⟨safe hf hp hε,(atom_count hp).trans_le hn,?_,?_⟩⟩
  · exact fun z _ => ⟨h t j hj z (allowed hp z),(Magnetic.Word.Geometry.limits t z
      (allowed hp z)).2⟩
  exact fun z _ z' _ => Magnetic.Word.Geometry.diameter t z z' (allowed hp z) (allowed hp z')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Ratio
end
