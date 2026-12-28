module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Inverse.Majorant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Branch.Convergence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A subadditive weight can be retained throughout the controlled
evolution. The scalar comparison system depends only on a common
coefficient envelope for the controls. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Inverse

open PowerSeries Selection.Terminal

variable {ι α : Type} [Fintype ι] {ρ θ c : ℝ} {P : Scalar} {w : ℕ → ℕ}

structure Weight (w : ℕ → ℕ) : Prop where
  zero : w 0 = 0
  add : ∀ i j, w (i+j) ≤ w i + w j

private theorem aggregate {U V : ℝ} {j k : ℕ}
    (hρ : 0 ≤ ρ) (hθ : θ ∈ Set.Icc (0:ℝ) 1) (hw : Weight w)
    (x y : ι → ℂ) (hx : (∑ i, ‖x i‖ * ρ^k) ≤ θ^(w k) * V)
    (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hy : 0 < k → ∀ i, ‖y i‖ * ρ^j ≤ θ^(w j) * U) :
    (∑ i, ‖y i * ((k:ℂ) * x i)‖ * ρ^(j+k)) ≤ θ^(w (j+k)) * (U * (k * V)) := by
  by_cases hk : k = 0
  · simp [hk]
  have ha := mul_nonneg (pow_nonneg hθ.1 (w j)) hU
  calc
    _ ≤ ∑ i, θ^(w j) * U * k * (‖x i‖ * ρ^k) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul,norm_mul,Complex.norm_natCast,pow_add]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hy (Nat.pos_of_ne_zero hk) i) (Nat.cast_nonneg k))
        (mul_nonneg (norm_nonneg _) (pow_nonneg hρ k)))
      ring
    _ ≤ θ^(w j) * U * k * (θ^(w k) * V) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hx (mul_nonneg ha (Nat.cast_nonneg _))
    _ = θ^(w j + w k) * (U * (k * V)) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hθ.1 hθ.2 (hw.add j k)) (by positivity)

variable {T : Observation ι α} {a : Arc ι} {z : α}

theorem weighted_estimate (hρ : 0 ≤ ρ) (hθ : θ ∈ Set.Icc (0:ℝ) 1) (hw : Weight w)
    (hp : Positive P) (h0 : constantCoeff P = 0) (hc : 0 ≤ c)
    (ht : ∀ v : List ι, ‖T.seed (v.foldl T.shift z)‖ ≤ c^(v.length+1) * v.length.factorial)
    (hb : ∀ k, (∑ i, ‖coeff k (a (MvPowerSeries.X i))‖ * ρ^k) ≤ θ^(w k) * coeff k P)
    (v : List ι) (n : ℕ) :
    ‖coeff n (T.lift a (v.foldl T.shift z))‖ * ρ^n ≤ θ^(w n) * coeff n (major c P v.length) := by
  induction n using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      rw [coeff_zero_eq_constantCoeff_apply,(T.controlled a).1,pow_zero,mul_one,hw.zero,
        pow_zero,one_mul,coeff_zero_eq_constantCoeff_apply,initial h0]
      exact ht v
    let b := v.foldl T.shift z
    have he : X * derivative (T.lift a b) =
        ∑ i, T.lift a (T.shift b i) * (X * derivative (a (MvPowerSeries.X i))) := by
      rw [(T.controlled a).2,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    have hm : X * derivative (major c P v.length) =
        major c P (v.length+1) * (X * derivative P) := by
      rw [major_derivative h0,mul_left_comm]
    have hne : ‖coeff n (X * derivative (T.lift a b))‖ = n * ‖coeff n (T.lift a b)‖ := by
      rw [coeff_euler,norm_mul,Complex.norm_natCast]
    have hnpos : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    apply le_of_mul_le_mul_left _ hnpos
    rw [← mul_assoc,← hne,he,map_sum,mul_left_comm (n:ℝ),← coeff_euler,hm,coeff_mul,Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hρ _)).trans ?_
    rw [Finset.sum_mul]
    have bound (i : ι) :
        ‖coeff n (T.lift a (T.shift b i) * (X * derivative (a (MvPowerSeries.X i))))‖ * ρ^n ≤
          ∑ d ∈ Finset.antidiagonal n, ‖coeff d.1 (T.lift a (T.shift b i)) *
            ((d.2:ℂ) * coeff d.2 (a (MvPowerSeries.X i)))‖ * ρ^n := by
      rw [coeff_mul,← Finset.sum_mul]
      simp only [coeff_euler]
      exact mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hρ _)
    refine (Finset.sum_le_sum fun i _ => bound i).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun d hd => ?_
    have heq : d.1 + d.2 = n := Finset.mem_antidiagonal.mp hd
    rw [coeff_euler,← heq]
    refine aggregate hρ hθ hw _ _ (hb d.2)
      (positive_major h0 hp hc _ _) (hp _) (fun h i => ?_)
    have ht' := ih d.1 (by omega) (v ++ [i])
    simpa only [b,List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,
      List.length_singleton] using ht'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Inverse
