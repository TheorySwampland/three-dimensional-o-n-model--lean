module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Polynomial

/-! Partition the marked subsets of a disjoint union by their two exact cardinalities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin

open Finset
open scoped Classical

variable {X Y a b : Finset Site} {k : ℕ}

abbrev Slice (X Y : Finset Site) (k : ℕ) :=
  Σ i : Fin (k+1), ↥(X.powersetCard i.val) × ↥(Y.powersetCard (k-i.val))

theorem join_mem (hd : Disjoint X Y) {i : ℕ} (hi : i ≤ k)
    (a : ↥(X.powersetCard i)) (b : ↥(Y.powersetCard (k-i))) :
    a.val ∪ b.val ∈ (X ∪ Y).powersetCard k := by
  obtain ⟨ha,ha'⟩ := mem_powersetCard.mp a.property
  obtain ⟨hb,hb'⟩ := mem_powersetCard.mp b.property
  refine mem_powersetCard.mpr ⟨union_subset_union ha hb,?_⟩
  rw [card_union_of_disjoint (hd.mono ha hb),ha',hb',Nat.add_sub_of_le hi]

def splice (hd : Disjoint X Y) (z : Slice X Y k) : ↥((X ∪ Y).powersetCard k) :=
  ⟨_,join_mem hd (Nat.le_of_lt_succ z.1.isLt) z.2.1 z.2.2⟩

theorem recover (hd : Disjoint X Y) (ha : a ⊆ X) (hb : b ⊆ Y) :
    (a ∪ b) ∩ X = a := by
  ext i
  rw [mem_inter,mem_union]
  exact ⟨fun h => h.1.elim id (fun hi => absurd (hb hi) (disjoint_left.mp hd h.2)),
    fun hi => ⟨Or.inl hi,ha hi⟩⟩

theorem splice_injective (hd : Disjoint X Y) :
    Function.Injective (splice (k := k) hd) := by
  rintro ⟨i,a,b⟩ ⟨j,c,d⟩ h
  have he : a.val ∪ b.val = c.val ∪ d.val := congrArg Subtype.val h
  obtain ⟨ha,ha'⟩ := mem_powersetCard.mp a.property
  obtain ⟨hb,_⟩ := mem_powersetCard.mp b.property
  obtain ⟨hc,hc'⟩ := mem_powersetCard.mp c.property
  obtain ⟨hd',_⟩ := mem_powersetCard.mp d.property
  have h₁ : a.val = c.val := by rw [← recover hd ha hb,he,recover hd hc hd']
  have h₂ : b.val = d.val := by
    have hv : b.val ∪ a.val = d.val ∪ c.val := by rw [union_comm,he,union_comm]
    rw [← recover hd.symm hb ha,hv,recover hd.symm hd' hc]
  have hij : i = j := Fin.ext (ha'.symm.trans ((congrArg card h₁).trans hc'))
  subst j
  rw [show a = c from Subtype.ext h₁,show b = d from Subtype.ext h₂]

theorem splice_surjective (hd : Disjoint X Y) :
    Function.Surjective (splice (k := k) hd) := by
  intro z
  obtain ⟨hz,hk⟩ := mem_powersetCard.mp z.property
  have he : (z.val ∩ X) ∪ (z.val ∩ Y) = z.val := by
    rw [← inter_union_distrib_left,inter_eq_left.mpr hz]
  have hu : Disjoint (z.val ∩ X) (z.val ∩ Y) := hd.mono inter_subset_right inter_subset_right
  have hc := card_union_of_disjoint hu
  rw [he,hk] at hc
  let i : Fin (k+1) := ⟨(z.val ∩ X).card,by omega⟩
  let a : ↥(X.powersetCard i.val) := ⟨z.val ∩ X,mem_powersetCard.mpr ⟨inter_subset_right,rfl⟩⟩
  let b : ↥(Y.powersetCard (k-i.val)) := ⟨z.val ∩ Y,mem_powersetCard.mpr
    ⟨inter_subset_right,by dsimp [i]; omega⟩⟩
  exact ⟨⟨i,a,b⟩,Subtype.ext he⟩

theorem sum_splice {E : Type} [AddCommMonoid E] (hd : Disjoint X Y)
    (f : ↥((X ∪ Y).powersetCard k) → E) (g : ∀ i, ↥(X.powersetCard i) →
      ↥(Y.powersetCard (k-i)) → E)
    (h : ∀ i, ∀ hi : i ≤ k, ∀ a b, f ⟨_,join_mem hd hi a b⟩ = g i a b) :
    ∑ z, f z = ∑ i ∈ range (k+1), ∑ a, ∑ b, g i a b := by
  let e := Equiv.ofBijective (splice (k := k) hd)
    ⟨splice_injective hd,splice_surjective hd⟩
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ a, ∑ b, g i a b) (k+1)]
  have he := Fintype.sum_equiv e (fun z => g z.1.val z.2.1 z.2.2) f
    (fun z => (h _ (Nat.le_of_lt_succ z.1.isLt) _ _).symm)
  rw [← he,Fintype.sum_sigma]
  exact sum_congr rfl fun i _ => Fintype.sum_prod_type _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
