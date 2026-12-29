module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Code.Read

/-! Discarding the recorded rings gives the original reduced state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel

open Matrix
open scoped Kronecker

variable {A U : Type} [Fintype A] [Fintype U] [DecidableEq A] [DecidableEq U]

def discardOp (u : U) : Matrix A (A × U) ℝ :=
  of fun a x => if x = (a,u) then 1 else 0

variable (A U) in
def discardRecord : Channel (A × U) A where
  n := Fintype.card U
  op m := discardOp ((Fintype.equivFin U).symm m)
  total := by
    let e := (Fintype.equivFin U).symm
    rw [e.sum_comp (fun u => (discardOp (A := A) u)ᵀ * discardOp u)]
    ext ⟨i,u⟩ ⟨j,v⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, transpose_apply, discardOp, of_apply, Prod.mk.injEq]
    by_cases hij : i = j
    · subst j
      by_cases huv : u = v
      · subst v
        simp [ite_and, mul_ite]
      · simp [ite_and, mul_ite, huv]
    · simp [ite_and, mul_ite, hij]

variable {B V : Type} [Fintype B] [Fintype V] [DecidableEq B] [DecidableEq V]

omit [Fintype A] [Fintype B] [Fintype U] [Fintype V] in
private theorem discard_tensor_entry (u : U) (v : V) (x : A × B) (y : (A × U) × (B × V)) :
    (discardOp u ⊗ₖ discardOp v) x y = if y = ((x.1,u),(x.2,v)) then 1 else 0 := by
  rcases y with ⟨a,b⟩
  simp only [discardOp, kroneckerMap_apply, Matrix.of_apply, Prod.mk.injEq, ite_and]
  split_ifs <;> simp_all

theorem discard_pair (M : Matrix ((A × U) × (B × V)) ((A × U) × (B × V)) ℝ)
    (x y : A × B) :
    (((discardRecord A U).tensor (discardRecord B V)).map M) x y =
      ∑ u, ∑ v, M ((x.1,u),(x.2,v)) ((y.1,u),(y.2,v)) := by
  let e := pairIndex (Fintype.card U) (Fintype.card V)
  let eu := (Fintype.equivFin U).symm
  let ev := (Fintype.equivFin V).symm
  let D (u : U) (v : V) : Matrix (A × B) ((A × U) × (B × V)) ℝ :=
    discardOp u ⊗ₖ discardOp v
  let G (u : U) (v : V) : ℝ := (D u v * M * (D u v)ᵀ) x y
  rw [map, Matrix.sum_apply]
  change (∑ m : Fin (Fintype.card (Fin (Fintype.card U) × Fin (Fintype.card V))),
    G (eu (e m).1) (ev (e m).2)) = _
  rw [e.sum_comp (fun p => G (eu p.1) (ev p.2)), Fintype.sum_prod_type]
  simp_rw [show ∀ i, (∑ j, G (eu i) (ev j)) = ∑ v, G (eu i) v from fun i =>
    ev.sum_comp (G (eu i))]
  rw [eu.sum_comp (fun u => ∑ v, G u v)]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [G, D, Matrix.mul_apply, transpose_apply, discard_tensor_entry]
  simp [ite_mul, mul_ite]

theorem discard_read_pair
    (M : Matrix ((A × U) × (B × V)) ((A × U) × (B × V)) ℝ) :
    ((discardRecord A U).tensor (discardRecord B V)).map
        (((readRecord A U).tensor (readRecord B V)).map M) =
      ((discardRecord A U).tensor (discardRecord B V)).map M := by
  ext x y
  simp only [discard_pair, read_pair, Redraw.block, ite_true, Matrix.submatrix_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel
end
