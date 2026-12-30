module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.ContinuousMap.Ordered
public import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Divide a nonnegative profile on the circle into n nonnegative pieces
whose supports have a length of order one over n. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
namespace Slope

open Finset Real

/-- The rotations of order n come within a step of every point. -/
theorem exists_near {n : ℕ} (hn : 0 < n) (z : Circle) :
    ∃ k < n, dist z (Circle.exp (2*π/n) ^ k) ≤ 2*π/n := by
  have hp : 0 < 2*π := by positivity
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨θ,⟨h₀,h₁⟩,rfl⟩ : ∃ θ : ℝ, (0 ≤ θ ∧ θ < 2*π) ∧ Circle.exp θ = z := by
    refine ⟨toIcoMod hp 0 (Complex.arg z),?_,?_⟩
    · have h := toIcoMod_mem_Ico hp 0 (Complex.arg z)
      rwa [zero_add] at h
    · rw [toIcoMod, Circle.periodic_exp.sub_zsmul_eq, Circle.exp_arg]
  have hs : 0 < 2*π/n := div_pos hp hn'
  let k := ⌊θ/(2*π/n)⌋₊
  have hk₁ : (k:ℝ) * (2*π/n) ≤ θ := (le_div_iff₀ hs).mp (Nat.floor_le (by positivity))
  have hk₂ : θ < (k+1:ℝ) * (2*π/n) := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one _)
  refine ⟨k,?_,?_⟩
  · refine (Nat.floor_lt (by positivity)).mpr ((div_lt_iff₀ hs).mpr ?_)
    rwa [mul_div_cancel₀ _ hn'.ne']
  · have he : Circle.exp (2*π/n) ^ k = Circle.exp (k*(2*π/n)) := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ih, ← Circle.exp_add]; congr 1; push_cast; ring
    rw [he]
    change dist (Circle.exp θ : ℂ) (Circle.exp (k*(2*π/n)) : ℂ) ≤ _
    rw [Complex.dist_eq, Circle.coe_exp, Circle.coe_exp]
    have hx := Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ - k*(2*π/n))
    have hf : Complex.exp (θ*Complex.I) - Complex.exp ((k*(2*π/n) : ℝ)*Complex.I) =
        Complex.exp ((k*(2*π/n) : ℝ)*Complex.I) *
          (Complex.exp (Complex.I * (θ - k*(2*π/n) : ℝ)) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [hf, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    refine hx.trans ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hk₁)]
    linarith only [hk₂]

theorem exists_pieces {f : C(Circle, ℝ)} (hf : 0 ≤ f) {n : ℕ} (hn : 0 < n) :
    ∃ (p : ℕ → C(Circle, ℝ)) (z : ℕ → Circle), (∀ i, 0 ≤ p i) ∧
      (∀ i w, 14/n < dist w (z i) → p i w = 0) ∧ (∀ i w, p i w ≠ 0 → f w ≠ 0) ∧
        ∑ i ∈ range n, p i = f := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  let z (i : ℕ) := Circle.exp (2*π/n) ^ i
  let t (i : ℕ) (x : Circle) : ℝ := max (14/n - dist x (z i)) 0
  have ht (i x) : 0 ≤ t i x := le_max_right _ _
  have hT (x : Circle) : 0 < ∑ i ∈ range n, t i x := by
    obtain ⟨k,hk,hd⟩ := exists_near hn x
    refine lt_of_lt_of_le ?_ (single_le_sum (fun i _ => ht i x) (mem_range.mpr hk))
    refine lt_max_of_lt_left (sub_pos.mpr (hd.trans_lt ?_))
    refine div_lt_div_of_pos_right ?_ hn'
    linarith only [pi_lt_four]
  have hc : Continuous fun x => ∑ i ∈ range n, t i x := by
    unfold t
    fun_prop
  refine ⟨fun i => ⟨fun x => f x * (t i x / ∑ j ∈ range n, t j x),?_⟩,z,?_,?_,?_,?_⟩
  · refine f.continuous.mul (Continuous.div ?_ hc fun x => (hT x).ne')
    unfold t
    fun_prop
  · exact fun i x => mul_nonneg (hf x) (div_nonneg (ht i x) (hT x).le)
  · intro i w hw
    change f w * (t i w / _) = 0
    rw [show t i w = 0 from max_eq_right (sub_nonpos.mpr hw.le), zero_div, mul_zero]
  · exact fun i w hw h => hw (by change f w * _ = 0; rw [h, zero_mul])
  · ext x
    rw [ContinuousMap.sum_apply]
    change ∑ i ∈ range n, f x * (t i x / ∑ j ∈ range n, t j x) = f x
    rw [← mul_sum, ← sum_div, div_self (hT x).ne', mul_one]

end Slope
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
