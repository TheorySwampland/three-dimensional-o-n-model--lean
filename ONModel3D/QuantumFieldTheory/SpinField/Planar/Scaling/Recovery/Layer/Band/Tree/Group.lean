module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Geometry

/-! Regrouping the initial letters. The array of histories is a
permutation of the initial array, so no letter is duplicated or lost.
The identities apply to any finite law at the root of each block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band.Tree

open MeasureTheory
open UniqueCFT.Report (Law)
open Letter (Sensor Word)
local notation "Ω" => SpinConfiguration 2

variable {A H : Type} {c : Site} {L m n r k : ℕ}

def group (H : Type) (m r : ℕ) : Word H (combine m r) ≃ Word (Word H r) m where
  toFun w i d := w (grid m r (i,d))
  invFun h j := h ((grid m r).symm j).1 ((grid m r).symm j).2
  left_inv := by intro w; funext j; simp
  right_inv := by intro h; funext i d; simp

/-- Retain just the first k layers of fine letters from the inside
blocks. The letter at the origin is part of the reading for k = 0. -/
def root (hk : k ≤ combine m r) (w : Word (Word H r) m) : Word H k :=
  extract hk ((group H m r).symm w)

theorem root_group (hm : m ≤ n) (hk : k ≤ combine m r)
    (w : Word H (combine n r)) :
    root hk (extract hm (group H n r w)) =
      extract (hk.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hm) _)) w := by
  funext i
  simp only [root,extract,group,Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk]
  have h := congrArg Subtype.val
    ((grid m r).apply_symm_apply ⟨i.val,Critical.Cut.box_subset hk i.property⟩)
  exact congrArg w (Subtype.ext h)

variable [Fintype H] (Q : Sensor H c L)

def grouped (r : ℕ) : Sensor (Word H r) c (combine r L) where
  read σ i := Law.array fun d => Q.read σ (child r i d)
  measurable _ h := Finset.measurable_prod _ fun d _ => Q.measurable _ (h d)
  support i h := fun _ _ he => Finset.prod_congr rfl fun d _ =>
    Q.support _ (h d) fun x hx => he x (child_subset c L r i d hx)

theorem grouped_mass (σ : Ω) (w : Word H (combine m r)) :
    (grouped Q r).weight (group H m r w) σ = Q.weight w σ := by
  have he := Fintype.prod_equiv (grid m r)
    (fun p => (Q.read σ (child r p.1.val p.2)).mass (w (grid m r p)))
    (fun j => (Q.read σ j.val).mass (w j)) (fun _ => rfl)
  rw [Fintype.prod_prod_type] at he
  exact he

def one [Fintype A] (r : ℕ) (K : Site → Word H r → Law A) :
    Tree A (Word H r) c (combine r L) :=
  ⟨grouped Q r,K⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band.Tree
end
