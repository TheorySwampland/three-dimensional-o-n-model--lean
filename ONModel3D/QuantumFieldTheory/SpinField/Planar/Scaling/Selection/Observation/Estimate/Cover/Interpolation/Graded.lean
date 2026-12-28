module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Interpolation.Power
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-! Estimate a polynomial layer by layer. Multiplication by
a centered coordinate raises the power of the mesh by one before
taking derivatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation

open Critical Filter Finset QFTInfra.Foundation
open Ward.Detector (point)
open scoped Topology ContDiff

structure Graded (p : Point 2) (h B : ℝ) (d : ℕ) (f : Point 2 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  bound : ∀ k ≤ 4, ‖iteratedFDeriv ℝ k f p‖ ≤ B*h^(d-k)

namespace Graded

variable {p o : Point 2} {h B c : ℝ} {d : ℕ} {f : Point 2 → ℝ}

theorem constant (p : Point 2) (hh : 0 ≤ h) (hu : h ≤ 1) (hB : 0 ≤ B)
    (hc : |c| ≤ B*h^d) :
    Graded p h B d (fun _ => c) := by
  refine ⟨contDiff_const,fun k _ => (constant_norm c p k).trans ?_⟩
  rw [Real.norm_eq_abs]
  exact hc.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hh hu (Nat.sub_le ..)) hB)

theorem coordinate (hf : Graded p h B d f) (hh : 0 ≤ h) (hu : h ≤ 1)
    (hB : 0 ≤ B) (hp : ‖p-o‖ ≤ 6*h) (i : Fin 3) :
    Graded p h (96*B) (d+1) (fun q => (q i - o i)*f q) := by
  have hc : ContDiff ℝ ∞ (fun q : Point 2 => q i - o i) := by fun_prop
  refine ⟨hc.mul hf.smooth,fun k hk => ?_⟩
  refine (norm_iteratedFDeriv_mul_le hc hf.smooth p (n := k) (by simp)).trans ?_
  have ht : ∑ j ∈ range (k+1), (k.choose j:ℝ) = 2^k := by exact_mod_cast Nat.sum_range_choose k
  have hm : (2:ℝ)^k ≤ 16 := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk).trans_eq
    (by norm_num)
  refine le_trans (b := (∑ j ∈ range (k+1), (k.choose j:ℝ)) * (6*B*h^(d+1-k))) ?_ ?_
  · rw [sum_mul]
    refine sum_le_sum fun j hj => ?_
    have hj' := mem_range_succ_iff.mp hj
    have he : d+1-k ≤ 1-j + (d-(k-j)) := by omega
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (coordinate_norm hp i j)
      (Nat.cast_nonneg _)) (hf.bound (k-j) (by omega)) (norm_nonneg _) (by positivity)).trans ?_
    rw [show (k.choose j:ℝ) * (6*h^(1-j)) * (B*h^(d-(k-j))) =
        (k.choose j:ℝ) * (6*B*h^(1-j + (d-(k-j)))) by rw [pow_add]; ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hh hu he) (by positivity)) (Nat.cast_nonneg _)
  rw [ht]
  exact (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 6*B*h^(d+1-k))).trans_eq (by ring)

theorem layer {F : Fin 3 → Point 2 → ℝ} (hh : 0 ≤ h) (hu : h ≤ 1) (hB : 0 ≤ B)
    (hp : ‖p-o‖ ≤ 6*h) (hc : |c| ≤ B*h^(d+1)) (hF : ∀ i, Graded p h B d (F i)) :
    Graded p h (289*B) (d+1) (Ward.Cubic.lift o c F) := by
  refine ⟨Ward.Cubic.lift_smooth _ _ (fun i => (hF i).smooth),fun k hk => ?_⟩
  let f (i : Fin 3) (q : Point 2) := (q i - o i) * F i q
  have hs (i) : Graded p h (96*B) (d+1) (f i) := (hF i).coordinate hh hu hB hp i
  have hr (i) : ContDiff ℝ k (f i) := (hs i).smooth.of_le (by simp)
  have he : ContDiff ℝ k (fun q => ∑ i, f i q) := ContDiff.sum fun i _ => hr i
  rw [show Ward.Cubic.lift o c F = (fun _ => c) + (fun q => ∑ i, f i q) from rfl,
    iteratedFDeriv_add_apply contDiffAt_const he.contDiffAt,
    iteratedFDeriv_fun_sum_apply (f := f) (fun i _ => (hr i).contDiffAt)]
  refine (norm_add_le ..).trans ((add_le_add ((constant p hh hu hB hc).bound k hk)
    ((norm_sum_le _ _).trans (sum_le_sum fun i _ => (hs i).bound k hk))).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

end Graded

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation
end
