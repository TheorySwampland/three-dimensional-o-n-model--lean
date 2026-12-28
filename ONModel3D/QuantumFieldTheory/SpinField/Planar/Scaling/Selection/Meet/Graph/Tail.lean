module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Control the high-order tail of the opened cuts in the moving
direction, with an exponent independent of the depth multiple. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph

open WordJet Filter Finset

open Asymptotics PowerSeries Real

variable {ι E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    {l : Filter ι} {y : ι → E} {a : ι → ℝ} {Z : ι → T}
    {p : ι → FormalMultilinearSeries ℝ E T} {U : ι → T →L[ℝ] T}
    {S : ι → Assembly T} {L H c : ℝ} {D b R j m : ℕ}

/-- On one piece, measure a coefficient only in the actual direction.
The square root of the scale pays for one degree. -/
theorem Piece.bound {P : Piece} {d : ℝ} (hd : 0 < d)
    (h : ∀ i ∈ P.slots, radius realNorm m (√d)⁻¹ (P.factor i).series ≤ (P.factor i).cost) :
    |coeff m P.series| ≤ P.cost * √d ^ m := by
  have hc : radius realNorm m (√d)⁻¹ P.series ≤ P.cost := by
    refine WordJet.prod_le (by simp) P.slots (fun i => (P.factor i).series)
      (B := fun i => 1 + 2 * (P.factor i).cost) fun i hi => ?_
    have hn : 0 ≤ (P.factor i).cost := (apply_nonneg _ _).trans (h i hi)
    exact (h i hi).trans (by linarith only [hn])
  have ht := (coeff_le_radius realNorm m (√d)⁻¹ le_rfl P.series).trans hc
  rwa [realNorm_eq, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hd)), inv_pow,
    ← div_eq_mul_inv, div_le_iff₀ (pow_pos (Real.sqrt_pos.mpr hd) _)] at ht

/-- The same loss works for every fixed order at the common depth.
Neither polarization nor a bound on the full multilinear map is needed. -/
theorem Opened.bound (h : Opened l y a Z U p S L H c D) (ha : PositiveScale l a) (i : ℕ) :
    ∀ᶠ s in l, ‖term p i y s‖ ≤ exp (2*L * window a s) * √(a s) ^ i := by
  filter_upwards [ha.pos, h.homogeneous i, h.cost,
    eventually_comap.mp (h.slots.control.bounded i)] with s hs he hc hv
  rw [he, mul_assoc, two_mul, Real.exp_add, mul_assoc]
  refine hc.2 _ _ (by positivity) fun x => ?_
  rw [(S s).graded]
  apply (Piece.bound hs (fun j hj => hv ⟨s,x,j,hj⟩ rfl)).trans
  exact mul_le_mul_of_nonneg_right (hc.1 x) (by positivity)

theorem Opened.tail (h : Opened l y a Z U p S L H c D) (ha : PositiveScale l a)
    (hb : 2*L ≤ b) (hj : 2*(b+R) ≤ j+1) (hm : j ≤ m) :
    (fun s => jet p m y s - jet p j y s) =O[l] fun s => a s ^ R := by
  have ht (i : ℕ) (hi : i ∈ Ico (j+1) (m+1)) : term p i y =O[l] fun s => a s ^ R := by
    refine (IsBigO.of_norm_eventuallyLE ?_).trans
      (ha.pay hb R (isBigO_refl (fun s => a s ^ (b+R)) l))
    filter_upwards [ha.pos, ha.zero.eventually_le_const zero_lt_one, h.bound ha i]
      with s hs hu he
    rw [Real.norm_of_nonneg (pow_nonneg hs.le _)]
    refine he.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
    have hr : √(a s) ≤ 1 := by simpa using Real.sqrt_le_sqrt hu
    exact (pow_le_pow_of_le_one (Real.sqrt_nonneg _) hr (hj.trans (mem_Ico.mp hi).1)).trans_eq
      (by rw [pow_mul, Real.sq_sqrt hs.le])
  refine (IsBigO.fun_sum (A := fun i => term p i y) ht).congr_left fun s => ?_
  exact sum_Ico_eq_sub (fun i => term p i y s) (Nat.succ_le_succ hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph
