module

public import ONModel3D.StatisticalMechanics.Cylinder.Cyclic.Delta
public import ONModel3D.StatisticalMechanics.Cylinder.Cyclic.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Diagonal.Insertions
import Mathlib.Tactic

/-! Diagonal-time estimate for an unnormalized finite atomic spin grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cyclic

open PhaseDiagram.Decay.Deficit Matrix Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace

variable {N L : ℕ+} {P : Type} [Fintype P] [DecidableEq P] {m p : ℕ}

omit [DecidableEq P] in
theorem total_expand (β : ℝ) (x : P → Spin N) (w : P → ℝ)
    (rev : Bool) (s : Fin m → Diagonal.Site L) (k : Fin m → ℕ) (i : Fin N) :
    Diagonal.total β x w (fun σ => ∏ j, delta rev (s j) (k j) i σ) =
      ∑ r : (j : Fin m) → Fin (k j + 1), (∏ j, coeff (k j) (r j)) *
        Diagonal.total β x w (fun σ => ∏ j, (σ (Diagonal.hop rev (s j) (r j).val)).val i) := by
  simp only [Diagonal.total, delta, Fintype.prod_sum, Finset.mul_sum, prod_mul_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => sum_congr rfl fun σ _ => ?_
  ring

theorem atomic (β : ℝ) (x : P → Spin N) (w : P → ℝ) (hm : 0 < m) (hp : 0 < p)
    (rev : Bool) (b : ZMod L.val) (s : Fin m → Diagonal.Site L)
    (k q : Fin m → ℕ) (i : Fin N)
    (hlen : ∑ j, Diagonal.span p (k j) (q j) = L.val)
    (hpos : ∀ j, Diagonal.level rev (s j) = b + ↑(∑ l ∈ Finset.Iio j, Diagonal.span p (k l) (q l)) + ↑(2*p))
    (hq : ∀ j, 2*p ≤ q j) :
    |Diagonal.total β x w (fun σ => ∏ j, delta rev (s j) (k j) i σ)| ≤
      (Diagonal.D L β x w ^ (p*m)).trace * ‖Diagonal.Q L β x w‖ ^ (L.val - 2*p*m) *
        ∏ j, (2 * (k j : ℝ) / p) ^ k j := by
  let F : Spin N → ℝ := fun t => t.val i
  have hF (t : Spin N) : |F t| ≤ 1 :=
    (PiLp.norm_apply_le t.val i).trans_eq (norm_eq_of_mem_sphere t)
  let X := fun j => Diagonal.insert x F (Diagonal.offset (s j) p)
  have hX (j : Fin m) : ‖X j‖ ≤ 1 := Diagonal.norm_insert_le x F hF _
  rw [total_expand]
  refine le_of_eq_of_le ?_ (bound hm hp (Diagonal.D_psd L β x w)
    (Diagonal.norm_D L β x w).le (Diagonal.norm_shift_le P (L := L) 1) k q X hX hq hlen)
  refine congrArg abs (sum_congr rfl fun r _ => congrArg (_ * ·) ?_)
  exact Diagonal.insertions_tail L β x w rev b hp s k q (fun j => (r j).val) (fun _ => F)
    hlen hpos (fun j => Nat.le_of_lt_succ (r j).isLt) hq

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cyclic
end
