module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Scale

/-! The ordered block rule for affine coordinate maps. Only the
partition with one block remains at every positive order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Shift

open Selection.Scale Finset

variable {ι X Y : Type} [NormedAddCommGroup Y]

def affine (A : Y) (U : X → Y) : List X → Y
  | [] => A
  | [x] => U x
  | _ => 0

private theorem zero (v : FieldWord ι X) (n : ℕ) (w : Fin n → ι) :
    expand v n w (fun _ => (0:Y)) = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [expand]
    | succ n =>
      rw [expand]
      exact sum_eq_zero fun j _ => sum_eq_zero fun _ _ => ih _ (by omega) _

private theorem chosen_last {n : ℕ} (s : Block (Fin.last n)) (w : Fin (n+1) → ι) :
    chosen s w = w := by
  have hc : s.val.card = n+1 := (mem_powersetCard.mp s.property).2
  have hu : s.val = univ := (card_eq_iff_eq_univ _).mp (hc.trans (Fintype.card_fin _).symm)
  have he := orderEmbOfFin_unique hc (f := id) (fun i => hu.symm ▸ mem_univ i) strictMono_id
  unfold chosen
  exact congrArg (fun f => w ∘ f) he.symm

private theorem only {n : ℕ} (v : FieldWord ι X) (w : Fin n → ι) (h : n = 0)
    (f : List X → Y) : expand v n w f = f [] := by
  subst n
  rw [expand]

private theorem tail {m : ℕ} (v : FieldWord ι X) (w : Fin m → ι) (h : m ≠ 0)
    (A : Y) (U : X → Y) (x : X) : expand v m w (fun t => affine A U (x :: t)) = 0 := by
  cases m with
  | zero => contradiction
  | succ m =>
    rw [expand]
    exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => zero _ _ _

theorem expand_affine (v : FieldWord ι X) (n : ℕ) (w : Fin (n+1) → ι)
    (A : Y) (U : X → Y) :
    expand v (n+1) w (affine A U) = U (v (n+1) w) := by
  rw [expand, sum_eq_single (Fin.last n)]
  · have hc : Fintype.card (Block (Fin.last n)) = 1 := by
      rw [block_card, Fin.val_last, Nat.choose_self]
    calc
      _ = ∑ _s : Block (Fin.last n), U (v (n+1) w) := by
        refine sum_congr rfl fun s _ => ?_
        rw [only _ _ (by simp),chosen_last]
        rfl
      _ = _ := by rw [sum_const,card_univ,hc,one_smul]
  · intro j _ hj
    have hn : n-j.val ≠ 0 := by
      intro h
      exact hj (Fin.ext (by simp; omega))
    exact sum_eq_zero fun _ _ => tail _ _ hn _ _ _
  · simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Shift
end
