module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Center.Inverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Norm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Rescale each test through the same interpolation node and control every lower jet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Center

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open UniqueCFT.Report (Law)
open Marginal
open scoped Classical

variable {Ω I : Type} [Fintype Ω] {k : ℕ}
    {f W : Ω → Direction} {F V : ℝ → Ω → Direction}

theorem scaled (k : ℕ) (g : Direction) :
    Grade.linked k (g,fun t => PowerSeries.rescale t g) := by
  let Y : Grade.Pair := ∑ i ∈ range (k+1), coeff i g • Grade.basis i i
  have hy : Y ∈ Grade.span k := by
    refine (Grade.span k).sum_mem fun i hi => (Grade.span k).smul_mem _ (Grade.generator le_rfl ?_)
    by_cases hk : k = 0
    · have := mem_range.mp hi
      subst k
      omega
    exact Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨Y,hy,fun i hi => ⟨?_,fun t => ?_⟩⟩
  · change coeff i g = coeff i Y.1
    simp only [Y,Prod.fst_sum,Prod.smul_fst,Grade.basis,map_sum,map_smul,smul_eq_mul,coeff_X_pow]
    rw [sum_eq_single_of_mem i (mem_range_succ_iff.mpr hi),ite_eq_left rfl,mul_one]
    intro j _ hj
    rw [ite_eq_right (by omega),mul_zero]
  change coeff i (PowerSeries.rescale t g) = coeff i (Y.2 t)
  simp only [Y,Prod.snd_sum,Prod.smul_snd,Grade.basis,Grade.mono,Finset.sum_apply,Pi.smul_apply,
    map_sum,map_smul,smul_eq_mul,coeff_C_mul_X_pow,coeff_rescale]
  rw [sum_eq_single_of_mem i (mem_range_succ_iff.mpr hi),ite_eq_left rfl]
  · ring
  intro j _ hj
  rw [ite_eq_right (by omega),mul_zero]

theorem scale_bound {i : ℕ} (hi : i ≤ k) (t : ℝ) (g : Direction) :
    testNorm i 1 (PowerSeries.rescale t g) ≤ (1+|t|)^k*testNorm k 1 g := by
  simp only [testNorm,radius_eq,realNorm_eq,coeff_rescale,abs_mul,abs_pow,abs_one,one_pow,
    mul_one,mul_sum]
  refine le_trans (b := ∑ j ∈ range (i+1), (1+|t|)^k*|coeff j g|) (sum_le_sum ?_)
    (sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => by positivity))
  intro j hj
  have hc : j ≤ k := (mem_range_succ_iff.mp hj).trans hi
  have ht : |t|^j ≤ (1+|t|)^k :=
    (pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left zero_le_one) j).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg t)) hc)
  simpa only [mul_comm] using mul_le_mul_of_nonneg_right ht (abs_nonneg (coeff j g))

theorem bounded {p : Law Ω} {r i : ℕ} {D : ℝ} (h : BoundedJet p k r D f)
    (hi : i ≤ k) (t : ℝ) :
    BoundedJet p i r ((1+|t|)^k*D) (fun y => PowerSeries.rescale t (f y)) := by
  unfold BoundedJet at *
  refine (h.mul (g := fun _ => (1+|t|)^k) (by positivity) (fun _ =>
    (abs_of_nonneg (by positivity)).le)).dom fun y => ?_
  rw [abs_of_nonneg (apply_nonneg ..),abs_mul,abs_of_nonneg (by positivity : 0 ≤ (1+|t|)^k),
    abs_of_nonneg (apply_nonneg ..)]
  exact scale_bound hi t _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Center
end
