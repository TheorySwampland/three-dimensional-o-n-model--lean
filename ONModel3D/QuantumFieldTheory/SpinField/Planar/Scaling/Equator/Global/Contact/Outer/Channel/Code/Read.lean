module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Code.Block

/-! Read both classical rings while keeping the quantum indices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel

open Matrix
open scoped Kronecker

variable (A U : Type) [Fintype A] [Fintype U] [DecidableEq A] [DecidableEq U]

def readRecord : Channel (A × U) (A × U) where
  n := Fintype.card U
  op m := diagonal fun i => if i.2 = (Fintype.equivFin U).symm m then 1 else 0
  total := by
    let e := (Fintype.equivFin U).symm
    let D (u : U) : Matrix (A × U) (A × U) ℝ := diagonal fun i => if i.2 = u then 1 else 0
    change (∑ m, (D (e m))ᵀ * D (e m)) = _
    rw [e.sum_comp (fun u => (D u)ᵀ * D u)]
    simp only [D, diagonal_transpose, diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst j
      simp [Matrix.sum_apply, mul_ite]
    · simp [Matrix.sum_apply, h]

variable {A U} {B V : Type} [Fintype B] [Fintype V] [DecidableEq B] [DecidableEq V]

theorem read_pair (M : Matrix ((A × U) × (B × V)) ((A × U) × (B × V)) ℝ) :
    ((readRecord A U).tensor (readRecord B V)).map M =
      Redraw.block (fun uv => M.submatrix (fun ab => ((ab.1,uv.1),(ab.2,uv.2)))
        (fun ab => ((ab.1,uv.1),(ab.2,uv.2)))) := by
  let e := pairIndex (Fintype.card U) (Fintype.card V)
  let D (u : U) (v : V) : Matrix ((A × U) × (B × V)) ((A × U) × (B × V)) ℝ :=
    (diagonal fun i : A × U => if i.2 = u then 1 else 0) ⊗ₖ
      (diagonal fun j : B × V => if j.2 = v then 1 else 0)
  let eu := (Fintype.equivFin U).symm
  let ev := (Fintype.equivFin V).symm
  change (∑ m : Fin (Fintype.card (Fin (Fintype.card U) × Fin (Fintype.card V))),
    D (eu (e m).1) (ev (e m).2) * M * (D (eu (e m).1) (ev (e m).2))ᵀ) = _
  rw [e.sum_comp (fun p => D (eu p.1) (ev p.2) * M * (D (eu p.1) (ev p.2))ᵀ),
    Fintype.sum_prod_type]
  simp_rw [show ∀ i, (∑ j, D (eu i) (ev j) * M * (D (eu i) (ev j))ᵀ) =
    ∑ v, D (eu i) v * M * (D (eu i) v)ᵀ from fun i =>
      ev.sum_comp (fun v => D (eu i) v * M * (D (eu i) v)ᵀ)]
  rw [eu.sum_comp (fun u => ∑ v, D u v * M * (D u v)ᵀ)]
  ext ⟨⟨i,u⟩,⟨j,v⟩⟩ ⟨⟨i',u'⟩,⟨j',v'⟩⟩
  rw [Redraw.block_apply]
  simp only [Matrix.submatrix_apply, Matrix.sum_apply, D, diagonal_kronecker_diagonal,
    diagonal_transpose, diagonal_mul, mul_diagonal]
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single v]
    · by_cases hu : u = u'
      · subst u'
        by_cases hv : v = v'
        · subst v'
          simp
        · simp [hv, Ne.symm hv]
      · simp [hu, Ne.symm hu]
    · intro t _ ht
      simp [Ne.symm ht]
    · simp
  · intro s _ hs
    simp [Ne.symm hs]
  · simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel
end
