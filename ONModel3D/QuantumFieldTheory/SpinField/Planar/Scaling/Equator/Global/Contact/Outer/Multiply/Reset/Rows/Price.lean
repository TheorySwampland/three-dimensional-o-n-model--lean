module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Reset.Sites.Coordinates
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Price
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Exterior
import Mathlib.Tactic.Tauto

/-! Every paired digit table has the same redraw price as the two
actual finite exterior observations of its patches. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Rows

open Filter Matrix MeasureTheory UniqueCFT.Entropy Loop.Time.Light
open Plane (block)
open Plane.Bridge (Config)
open Recovery.Block.Variation (cell)

private theorem leftError_site (ν : ProbabilityMeasure Config) {A B P Q R : Finset Sweep.Site}
    (ha : A ⊆ P) (hb : B ⊆ Q) (hd : Disjoint P Q) (hR : P ∪ Q ⊆ R) (k : ℕ)
    {I : Type} [DecidableEq I] (a : Entry.Head A P k → I) :
    Label.leftError a (Reset.siteTable ν ha hb hd R k) =
      Entry.left ν.toMeasure (Entry.head A P k) (Entry.observe (block k R \ block k P)) (Label.tag a) := by
  let S := block k P
  let T := block k Q
  let D := block k R
  let F := D \ (S ∪ T)
  let g := fun x : Config => (Entry.head B Q k x,Entry.observe F x)
  have h₁ : Disjoint T F := disjoint_sdiff_self_right.mono_left Finset.subset_union_right
  have h₂ : T ∪ F = D \ S := by
    ext i
    have h₃ : i ∈ T → i ∈ D := fun hi => Plane.block_mono le_rfl (Finset.subset_union_right.trans hR) hi
    have h₄ : i ∈ T → i ∉ S := fun hi => Finset.disjoint_left.mp (Plane.block_disjoint k hd).symm hi
    simp only [F,Finset.mem_union,Finset.mem_sdiff]
    tauto
  let e := (split h₁ h₂).trans ((Mutual.subsetSplit (Plane.block_mono (k := k) le_rfl hb)).prodCongr (Equiv.refl _))
  rw [Clamp.left_reindex ν.toMeasure _ (g := Entry.observe (block k R \ block k P)) (h := g)
    (Label.tag a) e (fun _ => rfl) |>.symm]
  symm
  refine Entry.left_matrix _ ((Entry.measurable_head _ _ _).prodMk (Entry.measurable_observe _)) _ ?_
  intro x y z
  change ν.toMeasure.real (cell (Entry.head A P k) x ∩ cell g (y,z)) =
    Label.Plane.array (Plane.data ν) D (Plane.block_mono le_rfl ha)
      (Plane.block_mono le_rfl hb) (Plane.block_disjoint k hd) (x,y) z
  rw [← Entry.rows_probability]
  congr 1
  ext σ
  simp only [cell,Set.mem_ofPred_eq,Set.mem_inter_iff,Prod.mk.injEq,g,Entry.rows,Entry.head,Entry.rim,and_assoc,F,S,T]

theorem paired_price {ν : ProbabilityMeasure Config} {A B P Q R : Sites} {k : ℕ → ℕ}
    (ha : ∀ i, A i ⊆ P i) (hb : ∀ i, B i ⊆ Q i) (hd : ∀ i, Disjoint (P i) (Q i))
    (hR : ∀ i, P i ∪ Q i ⊆ R i)
    {I J : Type} [DecidableEq I] [DecidableEq J]
    {a : ∀ i, Entry.Head (A i) (P i) (k i) → I} {b : ∀ i, Entry.Head (B i) (Q i) (k i) → J}
    {η θ : ℝ} (h₁ : Price (k := k) ν a η) (h₂ : Price (k := k) ν b θ) :
    ∀ᶠ i in atTop, let p := Reset.siteTable ν (ha i) (hb i) (hd i) (R i) (k i)
      Label.leftError (a i) p ≤ η ∧ Label.rightError (b i) p ≤ θ := by
  filter_upwards [h₁.exterior,h₂.exterior] with i hleft hright
  constructor
  · rw [leftError_site ν (ha i) (hb i) (hd i) (hR i) (k i)]
    exact hleft _ disjoint_sdiff_self_left
  · unfold Reset.siteTable
    rw [Label.Plane.right_swap]
    exact (leftError_site ν (hb i) (ha i) (hd i).symm (by simpa only [Finset.union_comm] using hR i) (k i) (b i)).trans_le
      (hright _ disjoint_sdiff_self_left)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Rows
end
