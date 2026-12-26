module

public import ONModel3D.StatisticalMechanics.Cylinder.Concentration.Definition
import Mathlib.Tactic

/-! A unit flow around a cyclic interval and its average over the terminal site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Concentration

open MeasureTheory Finset
open scoped InnerProductSpace

open Direction
open Cylinder.Periodic (T slice)
open PhaseDiagram (torusMean)

variable {n : ℕ} [NeZero n] {N L : ℕ+}

def arc (j k u : ZMod n) : ℝ :=
  if (u-j).val < (k-j).val then 1 else 0

omit [NeZero n] in
theorem arc_bound (j k u : ZMod n) : |arc j k u| ≤ 1 := by
  unfold arc
  split <;> simp

theorem arc_sum (j k : ZMod n) (f : ZMod n → ℝ) :
    ∑ u, arc j k u * (f u - f (u+1)) = f j - f k := by
  simp only [arc, ite_mul, one_mul, zero_mul, ← sum_filter]
  let q := (k-j).val
  have hq : q < n := ZMod.val_lt _
  have h := sum_range_sub' (fun i => f (j + (i : ZMod n))) q
  simp only [Nat.cast_zero, add_zero, q, ZMod.natCast_zmod_val, add_sub_cancel] at h
  refine Eq.trans ?_ h
  refine sum_bij (fun u _ => (u-j).val) (fun u hu => mem_range.mpr (mem_filter.mp hu).2)
    ?_ ?_ ?_
  · intro u _ v _ huv
    simpa using (ZMod.val_injective n huv : u-j = v-j)
  · intro i hi
    have hqi : i < (k-j).val := mem_range.mp hi
    have he : ((j + i : ZMod n) - j).val = i := by
      rw [add_sub_cancel_left, ZMod.val_cast_of_lt (hqi.trans hq)]
    exact ⟨j + i, mem_filter.mpr ⟨mem_univ _, he.trans_lt hqi⟩, he⟩
  · intro u _
    simp [← add_assoc]

def spread (j u : ZMod n) : ℝ := (n : ℝ)⁻¹ * ∑ k, arc j k u

theorem spread_bound (j u : ZMod n) : |spread j u| ≤ 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  rw [spread, abs_mul, abs_of_pos (inv_pos.mpr hn), inv_mul_le_iff₀ hn]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => arc_bound j k u).trans_eq ?_)
  simp [ZMod.card]

theorem spread_sum (j : ZMod n) (f : ZMod n → ℝ) :
    ∑ u, spread j u * (f u - f (u+1)) = f j - (n : ℝ)⁻¹ * ∑ k, f k := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  simp only [spread, mul_assoc, ← mul_sum, sum_mul]
  rw [sum_comm]
  simp only [arc_sum, sum_sub_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  field_simp

theorem coord_sum {I : Type} [Fintype I] (f : I → SpinSpace N) (c : Fin N) :
    (∑ i, f i) c = ∑ i, f i c :=
  map_sum (EuclideanSpace.proj c : SpinSpace N →L[ℝ] ℝ) f _

omit [NeZero n] in
theorem layer_coord (j : ZMod n) (σ : T n L → Spin N) (c : Fin N) :
    layerMean (slice j σ) c =
      ((L.val : ℝ)^2)⁻¹ * ∑ x : ZMod L.val × ZMod L.val, (σ (j,x)).val c := by
  rw [layerMean, PiLp.smul_apply, smul_eq_mul, coord_sum]
  exact congrArg (_ * ·) (Equiv.sum_comp (finTwoArrowEquiv (ZMod L.val))
    (fun x => (σ (j,x)).val c))

theorem torus_coord (σ : T n L → Spin N) (c : Fin N) :
    torusMean σ c = (n : ℝ)⁻¹ * ∑ j, layerMean (slice j σ) c := by
  rw [torusMean, PiLp.smul_apply, smul_eq_mul, coord_sum, Fintype.sum_prod_type]
  simp only [layer_coord, ← mul_sum, T, Fintype.card_prod, ZMod.card, Nat.cast_mul, pow_two,
    mul_inv_rev]
  ring


end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Concentration
end
