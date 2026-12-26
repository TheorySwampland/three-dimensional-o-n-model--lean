module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Contract.Column
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Norm

/-! The product of all factors in a fixed partition. The touched directions are
unit Hilbert–Schmidt tensors. Each mixed block pays its indicated bipartition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Contract

open Finset Table.Partition

variable {m b : ℕ} {A : Finset (Slot m b)} {V : Type}

/-- Number of columns which do not meet the partition. -/
def spare (A : Finset (Slot m b)) : ℕ := #(hit A)ᶜ

theorem spare_add : spare A + #(hit A) = m := by
  rw [spare,add_comm,card_add_card_compl,Fintype.card_fin]

theorem spare_bounds : spare A ≤ m ∧ m ≤ spare A + #A := by
  have h := spare_add (A := A)
  have h₁ : #(hit A) ≤ #A := card_image_le
  omega

def untouched (A : Finset (Slot m b)) : Fin (spare A) ≃ ↥(hit A)ᶜ :=
  (Finset.equivFin _).symm

def place (A : Finset (Slot m b)) (a : Slot (spare A) b) : Slot m b :=
  ((untouched A a.1).val,a.2)

theorem place_inj : Function.Injective (place A) :=
  fun _ _ h => Prod.ext ((untouched A).injective (Subtype.ext (congrArg Prod.fst h)))
    (congrArg (Prod.snd : Slot m b → Fin b) h)

theorem place_mem (a : Slot (spare A) b) : place A a ∈ free A :=
  mem_free.mpr (mem_compl.mp (untouched A a.1).property)

theorem place_image : univ.image (place A) = free A := by
  ext a
  constructor
  · intro h
    obtain ⟨u,_,rfl⟩ := mem_image.mp h
    exact place_mem _
  · intro h
    let y : ↥(hit A)ᶜ := ⟨a.1,mem_compl.mpr (mem_free.mp h)⟩
    exact mem_image.mpr ⟨((untouched A).symm y,a.2),mem_univ _,by simp [place,y]⟩

theorem col_image (i : Fin m) :
    univ.image (fun a : Fin b => (i,a)) = univ.filter fun a => a.1 = i := by
  ext ⟨j,a⟩
  simp [eq_comm]

theorem sub_image {J : Type} [DecidableEq J] (U : Finset J) :
    univ.image (Subtype.val : ↥U → J) = U := by ext; simp

variable (π : Finpartition A) (L : (Fin b → V) → ℝ) (K : Family (Slot m b) V)
    (Z : (↥(Aᶜ) → V) → ℝ) (H : (Slot (spare A) b → V) → ℝ)

def entry : Node π → (Slot m b → V) → ℝ
  | .inl i => fun x => L fun a => x (i.val,a)
  | .inr (.inl B) => fun x => K B.val fun a => x a.val
  | .inr (.inr false) => fun x => H (x ∘ place A)
  | .inr (.inr true) => fun x => Z fun a => x a.val

def rate [Fintype V] (c : Finset (Slot m b) → ℝ) : Node π → ℝ
  | .inl _ => 1
  | .inr (.inl B) => c B.val
  | .inr (.inr false) => size H
  | .inr (.inr true) => size Z

theorem entry_prod (x : Slot m b → V) :
    ∏ i, entry π L K Z H i x =
      (∏ i ∈ hit A, L fun a => x (i,a)) *
      ((∏ B ∈ π.parts, K B fun a => x a.val) *
        (Z (fun a => x a.val) * H (x ∘ place A))) := by
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_bool,
    ← prod_coe_sort (hit A) (fun i => L fun a => x (i,a)),
    ← prod_coe_sort π.parts (fun B => K B fun a => x a.val)]
  rfl

theorem rate_prod [Fintype V] (c : Finset (Slot m b) → ℝ) :
    ∏ i, rate π Z H c i = (∏ B ∈ π.parts, c B) * (size Z * size H) := by
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_bool,← prod_coe_sort π.parts c]
  simp only [rate,prod_const_one,one_mul]

variable [DecidableEq V] [Fintype V]

theorem entry_step (c : Finset (Slot m b) → ℝ) (hL : size L ≤ 1)
    (hK : ∀ B ∈ π.parts, ∀ (s : ↥B → Prop) [DecidablePred s],
      (∃ i, s i) → (∃ i, ¬s i) → Bound (bend s (K B)) (c B))
    (hπ : ∀ B ∈ π.parts, ¬Within Prod.fst B) (i : Node π) :
    Step (sites π i) (incoming (sites π) (time π) i) (entry π L K Z H i) (rate π Z H c i) := by
  have h := incoming_sub π i
  rcases i with j | B | (_ | _)
  · exact Step.of_size (e := fun a : Fin b => (j.val,a)) (T := L) h (fun _ _ he => congrArg Prod.snd he) (col_image j.val) hL
  · exact Step.of_bend (e := (Subtype.val : ↥B.val → _)) (T := K B.val) h Subtype.val_injective (sub_image B.val)
      (hK B.val B.property _ (has_input π B) (has_output π B (hπ _ B.property)))
  · exact Step.of_size (e := place A) (T := H) h place_inj place_image (le_refl (size H))
  · exact Step.of_size (e := (Subtype.val : ↥(Aᶜ) → _)) (T := Z) h Subtype.val_injective (sub_image Aᶜ) (le_refl (size Z))

theorem entry_bound (c : Finset (Slot m b) → ℝ) (hL : size L ≤ 1)
    (hK : ∀ B ∈ π.parts, ∀ (s : ↥B → Prop) [DecidablePred s],
      (∃ i, s i) → (∃ i, ¬s i) → Bound (bend s (K B)) (c B))
    (hπ : ∀ B ∈ π.parts, ¬Within Prod.fst B) :
    |∑ x : Slot m b → V, (∏ i ∈ hit A, L fun a => x (i,a)) *
      ((∏ B ∈ π.parts, K B fun a => x a.val) *
        (Z (fun a => x a.val) * H (x ∘ place A)))| ≤
      (∏ B ∈ π.parts, c B) * (size Z * size H) := by
  have h := run (sites π) (time π) (pairs π)
    (entry_step π L K Z H c hL hK hπ)
  simp_rw [entry_prod,rate_prod] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Contract
end
