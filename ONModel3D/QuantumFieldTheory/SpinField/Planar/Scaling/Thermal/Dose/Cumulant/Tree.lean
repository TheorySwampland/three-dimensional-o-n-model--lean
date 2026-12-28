module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant.Shape

/-! Gluing one rooted tree on each part to a single ordered forest.
The rank need not be injective on the individual trees. A fixed ordering
of the labels breaks every tie after gluing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant

open Finset Forest

structure Tree (I : Type) where
  root : I
  parent : I → I
  rank : I → ℕ

instance {I : Type} [Nonempty I] : Nonempty (Tree I) :=
  ⟨⟨Classical.arbitrary I,id,fun _ => 0⟩⟩

variable {I : Type} [Fintype I] [DecidableEq I] {π : Partition I}
  {t : Finset I → Tree I} {A : Finset I} {i : I} {K : ℕ}

def Tree.Fits (u : Tree I) (A : Finset I) : Prop :=
  u.root ∈ A ∧ ∀ i ∈ A, i ≠ u.root → u.parent i ∈ A ∧ u.rank (u.parent i) < u.rank i

def Covers (π : Partition I) (t : Finset I → Tree I) : Prop :=
  ∀ A ∈ π.parts, (t A).Fits A

def seed (π : Partition I) (t : Finset I → Tree I) : Finset I :=
  π.parts.image (fun A => (t A).root)

theorem Covers.mem_seed (h : Covers π t) (hA : A ∈ π.parts) (hi : i ∈ A) :
    i ∈ seed π t ↔ i = (t A).root := by
  constructor
  · intro h'
    obtain ⟨B,hB,rfl⟩ := mem_image.mp h'
    have := π.eq_of_mem_parts hB hA (h _ hB).1 hi
    rw [this]
  · intro e
    rw [e]
    exact mem_image_of_mem (fun A => (t A).root) hA

theorem Covers.roots (h : Covers π t) (hc : ∀ A ∈ π.parts, A.card ≤ K) :
    seed π t ∈ roots I K := by
  have hi : Set.InjOn (fun A => (t A).root) (π.parts : Set (Finset I)) := by
    intro A hA B hB he
    change (t A).root = (t B).root at he
    exact π.eq_of_mem_parts hA hB (h _ hA).1 (he.symm ▸ (h _ hB).1)
  refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),?_⟩
  have hs := sum_le_card_nsmul π.parts card K hc
  rw [π.sum_card_parts,card_univ,nsmul_eq_mul,Nat.cast_id,mul_comm] at hs
  rw [seed,card_image_of_injOn hi]
  exact hs

def glue (π : Partition I) (t : Finset I → Tree I) : Shape I :=
  ⟨seed π t, fun i => (t (π.part i.val)).parent i.val⟩

theorem Covers.step (h : Covers π t) (i : ↥((seed π t)ᶜ)) :
    π.part ((glue π t).2 i) = π.part i.val ∧
      (t (π.part i.val)).rank ((glue π t).2 i) < (t (π.part i.val)).rank i.val := by
  have hA := π.part_mem.mpr (mem_univ i.val)
  have hs := (h.mem_seed hA (π.mem_part (mem_univ i.val))).not.mp (mem_compl.mp i.property)
  obtain ⟨hp,hr⟩ := (h _ hA).2 _ (π.mem_part (mem_univ i.val)) hs
  exact ⟨π.part_eq_of_mem hA hp,hr⟩

theorem Covers.realizes (h : Covers π t) : Realizes (glue π t) π := by
  refine ⟨fun i => (h.step i).1,?_⟩
  exact fun _ hA i hi hi' j hj hj' =>
    ((h.mem_seed hA hi').mp hi).trans ((h.mem_seed hA hj').mp hj).symm

private theorem ordered_rank {s : Finset I} {p : ↥(sᶜ) → I} (f : I → ℕ)
    (h : ∀ i, f (p i) < f i.val) : Ordered s p := by
  let N := Fintype.card I
  let e := Fintype.equivFin I
  let F := fun i => f i * N + (e i).val
  have hs (i j : I) (hij : f i < f j) : F i < F j := by
    have h₁ : (e i).val < N := (e i).isLt
    have h₂ := Nat.mul_le_mul_right N hij
    rw [Nat.succ_mul] at h₂
    unfold F
    omega
  refine ⟨F,?_,fun i => hs _ _ (h i)⟩
  intro i j he
  have hfi := le_of_not_gt fun h => (hs _ _ h).ne he.symm
  have hfj := le_of_not_gt fun h => (hs _ _ h).ne he
  unfold F at he
  rw [hfi.antisymm hfj] at he
  exact e.injective (Fin.ext (Nat.add_left_cancel he))

theorem Covers.ordered (h : Covers π t) : Ordered (seed π t) (glue π t).2 := by
  refine ordered_rank (fun i => (t (π.part i)).rank i) fun i => ?_
  rw [(h.step i).1]
  exact (h.step i).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant
end
