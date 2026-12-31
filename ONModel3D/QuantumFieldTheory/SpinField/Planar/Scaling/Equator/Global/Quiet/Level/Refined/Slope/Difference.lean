module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Slope.Change
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! After vertical translation the difference quotient acts on
the smooth compact test, and is bounded by its Lipschitz constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Slope

open Set Filter MeasureTheory Real
open Refined.Latitude (belt widths)
open Refined.Bow (pitch)
open Loop (patch Weight)
open scoped Topology

open scoped NNReal

variable {B : ℕ} {θ r : ℝ} {η : ℝ × ℝ → ℝ} {f : ℝ → ℝ}

def symmetric (g : ℝ → ℝ) (r d : ℝ) := d⁻¹ * (g (r+d) - g (r-d))

theorem symmetric_limit {g : ℝ → ℝ} (h : ContDiff ℝ 1 g) (r : ℝ) :
    Tendsto (symmetric g r) (𝓝[>] 0) (𝓝 (2 * deriv g r)) := by
  have hd := (h.differentiable one_ne_zero r).hasDerivAt
  have hv : HasDerivAt (fun d => g (r-d)) (-(deriv g r)) 0 := by
    have hi : HasDerivAt (fun d : ℝ => r-d) (-1) 0 := by simpa using (hasDerivAt_id' (0:ℝ)).const_sub r
    refine (HasDerivAt.scomp_of_eq (0:ℝ) hd hi (by simp)).congr_deriv ?_
    rw [smul_eq_mul,neg_one_mul]
  have hh := hd.tendsto_slope_zero_right.sub hv.tendsto_slope_zero_right
  rw [sub_neg_eq_add,← two_mul] at hh
  refine hh.congr fun d => ?_
  simp only [symmetric,smul_eq_mul,zero_add,sub_zero]
  ring

def tested (η : ℝ × ℝ → ℝ) (f : ℝ → ℝ) (B : ℕ) (e : Bool) (j : ℕ) (z : ℝ × ℝ) :=
  (2*π / mesh e j) * (weight η (shift B e j) z - weight η (-shift B e j) z) * f z.2

theorem tested_limit (hw : Weight η) (hs : tsupport η ⊆ patch)
    (f : ℝ → ℝ) (hB : 0 < B) (e : Bool) (z : ℝ × ℝ) :
    Tendsto (fun j => tested η f B e j z) atTop (𝓝 (Dyadic.radial f η z)) := by
  by_cases ht : z.1 ∈ belt
  · have hp : Tendsto (fun j => shift B e j z.1) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨shift_zero B e ht,?_⟩
      filter_upwards [small e one_pos,shift_bounds B e] with j hj hh
      exact (div_pos hj.1 (by norm_num : (0:ℝ) < 100)).trans_le (hh _ ht).1
    have hr := (symmetric_limit (Latitude.test_smooth hw z.1) z.2).comp hp
    have hh := (((speed hB e ht).const_mul (2*π)).mul hr).mul_const (f z.2)
    rw [mul_div_cancel₀ _ (mul_pos two_pos pi_pos).ne',Latitude.test_deriv hw] at hh
    rw [Dyadic.radial,show 2*sin z.1*f z.2*fderiv ℝ η z (0,1) =
      sin z.1*(2*fderiv ℝ η (z.1,z.2) (0,1))*f z.2 from by rw [Prod.mk.eta]; ring]
    refine hh.congr' ?_
    filter_upwards [hp.eventually self_mem_nhdsWithin] with j hj
    change 0 < shift B e j z.1 at hj
    simp only [Function.comp_apply,symmetric,tested,weight,Pi.neg_apply,← sub_eq_add_neg]
    field_simp
  have hz : z ∉ tsupport η := fun h => ht (hs h).1
  simp only [tested,weight,vanishes hs ht,sub_zero,mul_zero,zero_mul,Dyadic.radial,
    fderiv_of_notMem_tsupport ℝ hz,zero_apply]
  exact tendsto_const_nhds

theorem tested_bound {L : ℝ≥0} (hl : LipschitzWith L η) (hs : tsupport η ⊆ patch)
    (f : ℝ → ℝ) (B : ℕ) (e : Bool) :
    ∀ᶠ j in atTop, ∀ z, ‖tested η f B e j z‖ ≤ major (4*π*L) f z := by
  filter_upwards [shift_bounds B e,small e one_pos] with j hj hh z
  rw [tested,Real.norm_eq_abs,abs_mul,major]
  by_cases ht : z.1 ∈ belt
  · rw [indicator_of_mem ht]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hp := hj z.1 ht
    have hd := hl.dist_le_mul (z.1,z.2 + shift B e j z.1) (z.1,z.2 + (-shift B e j) z.1)
    rw [Real.dist_eq,Prod.dist_eq,dist_self,max_eq_right dist_nonneg,Real.dist_eq,
      Pi.neg_apply,add_sub_add_left_eq_sub,sub_neg_eq_add,abs_of_nonneg
        (by linarith only [hp.1,hh.1] : 0 ≤ shift B e j z.1 + shift B e j z.1)] at hd
    rw [abs_mul,abs_of_pos (div_pos (mul_pos two_pos pi_pos) hh.1),div_mul_eq_mul_div,div_le_iff₀ hh.1]
    unfold weight
    rw [Pi.neg_apply]
    have hv := hd.trans (mul_le_mul_of_nonneg_left (add_le_add hp.2 hp.2) (NNReal.coe_nonneg L))
    exact (mul_le_mul_of_nonneg_left hv (mul_pos two_pos pi_pos).le).trans_eq (by ring)
  rw [indicator_of_notMem ht,weight,weight,vanishes hs ht,vanishes hs ht,sub_zero,mul_zero,
    abs_zero,zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Slope
end
