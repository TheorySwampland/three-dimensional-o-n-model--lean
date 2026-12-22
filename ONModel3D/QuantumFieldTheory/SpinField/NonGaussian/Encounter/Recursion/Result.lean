module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Recursion.Iteration
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Sampling.Result
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cover the magnetic window by cubes at the largest available power
of L. This gives the second moment in large-charge/encounter.md (3) for
the independent site marks of large-charge/jointgate.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter

open Recursion

variable {m L R r : ℕ} {Y K C : ℝ} {V : ℕ → ℝ} {W : (Sample → ℝ) →ₗ[ℝ] ℝ}

/-- The constant depends only on the tuple size, grid factor and the
two uniform constants, independently of the outer radius. -/
def momentConstant (m L : ℕ) (K C : ℝ) : ℝ :=
  (((3 * L : ℕ) : ℝ)^3)^2 * (localConstant m K * C)

theorem momentConstant_pos (m : ℕ) (hL : 2 ≤ L) (hK : 0 < K) (hC : 1 ≤ C) :
    0 < momentConstant m L K C := by
  have hp := localConstant_pos m hK
  have hl : 0 < L := by omega
  have hc := zero_lt_one.trans_le hC
  unfold momentConstant
  positivity

private theorem cover_square (hR : R < L*r) (s : Sample) :
    count (box R) s ^ 2 ≤ ((3 * L : ℕ) : ℝ)^3 * ∑ i : Fin 3 → Fin (3 * L),
      count (cube (child (fun _ => -(R : ℤ)) r i) r ∩ box R) s ^ 2 := by
  have ha := cover_box hR (show s.marks ∩ box R ⊆ box R from Finset.inter_subset_right)
  have hb : count (box R) s ≤ ∑ i : Fin 3 → Fin (3 * L),
      count (cube (child (fun _ => -(R : ℤ)) r i) r ∩ box R) s := by
    unfold count
    simp only [Finset.inter_assoc, Finset.inter_comm (box R)] at ha
    exact_mod_cast ha
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hb 2).trans (sq_sum_le_card_mul_sum_sq.trans ?_)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]

private theorem cover_moment (hW : Monotone W) (hR : R < L*r)
    (h : ∀ o : Site, W (fun s => count (cube o r ∩ box R) s ^ 2) ≤
      localConstant m K * C * Y^2) :
    W (fun s => count (box R) s ^ 2) ≤ momentConstant m L K C * Y^2 := by
  let A (i : Fin 3 → Fin (3 * L)) := child (fun _ => -(R : ℤ)) r i
  have he : (fun s => count (box R) s ^ 2) ≤
      ((3 * L : ℕ) : ℝ)^3 • (∑ i, fun s => count (cube (A i) r ∩ box R) s ^ 2) := by
    intro s
    simpa only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] using cover_square hR s
  have hb := hW he
  rw [map_smul, smul_eq_mul, map_sum] at hb
  have hu := Finset.sum_le_sum (s := Finset.univ) fun i _ => h (A i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow] at hu
  refine hb.trans ((mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq ?_)
  unfold momentConstant
  ring

/-- The moment bound uses only the marked one-point and ordered tuple
bounds on the same functional. No independence across scales is assumed. -/
theorem second_moment (hm : 3 ≤ m) (hL : 2 ≤ L) (hR : 1 ≤ R)
    (hY : 0 < Y) (hK : 0 < K) (_hC : 1 ≤ C) (hW : Monotone W)
    (hV : ∀ r : ℕ, 1 ≤ r → r ≤ R → 1 ≤ V r ∧ V r ≤ C * Y)
    (hstep : ∀ l : ℕ, 1 ≤ l → L*l ≤ R → 54 * ((m : ℝ)^2 + 4)^2 * V l ≤ V (L*l) / 2)
    (hfirst : ∀ o : Site, ∀ r : ℕ, 1 ≤ r → r ≤ R →
      W (count (cube o r ∩ box R)) ≤ K * ((r : ℝ) / R)^3 * Y)
    (hchain : ∀ o : Site, ∀ l : ℕ, 1 ≤ l → L*l ≤ R →
      W (tuples (cube o (L*l) ∩ box R) m l) ≤
        K * (((L*l : ℕ) : ℝ) / R)^3 * Y * V (L*l)^(m-1)) :
    W (fun s => count (box R) s ^ 2) ≤ momentConstant m L K C * Y ^ 2 := by
  let n := Nat.log L R
  have hr : L^n ≤ R := Nat.pow_log_le_self L (by omega)
  have hc : R < L * L^n := by
    rw [← pow_succ']
    exact Nat.lt_pow_succ_log_self hL _
  refine cover_moment hW hc fun o => ?_
  have hp := localConstant_pos m hK
  have hv := hV _ (Nat.one_le_pow n L (by omega)) hr
  have ht : (((L^n : ℕ) : ℝ) / R)^3 ≤ 1 := by
    apply pow_le_one₀ (by positivity)
    exact (div_le_one (by positivity : (0 : ℝ) < R)).mpr (by exact_mod_cast hr)
  refine (cube_moment hm hL hY hK (fun r h h' => (hV r h h').1) hstep hfirst hchain
    ?_ n hr o).trans ?_
  · intro z l hl hlR
    have hu := (hV (L*l) (Nat.mul_pos (by omega) hl) hlR).1
    refine map_step hW z fun s => sample_step hm hl (zero_lt_one.trans_le hu) z s ?_
    exact sampling s.endpt (s.inj₁.mono (fun _ h => (Finset.mem_inter.mp h).1))
      (s.inj₂.mono (fun _ h => (Finset.mem_inter.mp h).1)) hm hl
  · calc
      _ ≤ localConstant m K * (1 * Y) * (C * Y) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht hY.le) hp.le)
          hv.2 (zero_le_one.trans hv.1) (by positivity)
      _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter
end
