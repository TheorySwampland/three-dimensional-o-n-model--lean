module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Lattice.Convolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Lattice.Difference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The finite-order test is sampled at the real scale before rounding.
Smoothing to accuracy one over the cube of the integer scale leaves
an error of order one mesh after both differences. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Lattice

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction
open Selection.Observation.Estimate.Discrete (Raw vector diff shift_sum)
open Displacement (step central divergence)
open QFTInfra.LatticeMaximalCorrelation (shift shift_smul shift_sub shift_shift)
open Response (mesh mesh_val)

variable {n : ℕ} {s c ε : ℝ} {f : Point 2 → ℝ} {v w : Site → ℝ}

private theorem rescale (hf : Test f) (hc : 2/3 ≤ c) (hu : c ≤ 1) (hε : 0 < ε) :
    ∃ g : RealTest, (∀ x, 2 ≤ ‖x‖ → g x = 0) ∧
      (∀ q : ℕ, q ≤ 4 → ∀ x, ‖iteratedFDeriv ℝ q g x‖ ≤ 1) ∧
      (∀ x, |f (c • x) - g x| ≤ ε) := by
  let L : Point 2 →L[ℝ] Point 2 := c • ContinuousLinearMap.id ℝ _
  have hc' : 0 < c := by linarith
  have hl : ‖L‖ ≤ 1 := by
    rw [show L = c • ContinuousLinearMap.id ℝ (Point 2) from rfl,norm_smul,
      ContinuousLinearMap.norm_id,Real.norm_of_nonneg hc'.le,mul_one]
    exact hu
  refine mollify (hf.smooth.comp L.contDiff) ?_ ?_ hε
  · intro x hx
    change f (L x) = 0
    apply image_eq_zero_of_notMem_tsupport
    intro ht
    have he := hf.support ht
    rw [Metric.mem_ball,dist_zero_right] at he
    change ‖c • x‖ < 1 at he
    rw [norm_smul,Real.norm_of_nonneg hc'.le] at he
    linarith only [he,mul_le_mul hc hx (by norm_num) hc'.le]
  intro q hq x
  rw [L.iteratedFDeriv_comp_right hf.smooth x (by norm_cast; omega)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hf.bound q (by omega) _))
  rw [Finset.prod_const]
  exact pow_le_one₀ (norm_nonneg _) hl

private theorem diff_close (hn : 0 < n) (he : ∀ z, |v z - w z| ≤ ε) (i : Fin 3) (z : Site) :
    |diff (mesh n) i v z - diff (mesh n) i w z| ≤ n * ε := by
  rw [diff,diff,mesh_val hn,inv_inv,← mul_sub,sub_sub_sub_comm,abs_mul,abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((abs_sub ..).trans
    (add_le_add (he _) (he _))) (by positivity : 0 ≤ (n:ℝ)/2)).trans_eq ?_
  ring

theorem scale_floor (hn : 2 ≤ n) (hs : ⌊s⌋₊ = n) :
    0 < s ∧ 2/3 ≤ (n:ℝ)/s ∧ (n:ℝ)/s ≤ 1 ∧ s/n ≤ 2 := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hs' : 0 < s := Nat.pos_of_floor_pos (by omega)
  have hl : (n:ℝ) ≤ s := by rw [← hs]; exact Nat.floor_le hs'.le
  have hu : s < (n:ℝ) + 1 := by rw [← hs]; exact Nat.lt_floor_add_one _
  exact ⟨hs',(le_div_iff₀ hs').mpr (by linarith),(div_le_one hs').mpr hl,
    (div_le_iff₀ (by linarith : (0:ℝ) < n)).mpr (by linarith)⟩

theorem approximate (hf : Test f) (hn : 2 ≤ n) (hs : ⌊s⌋₊ = n) :
    ∃ g : RealTest, (∀ x, 2 ≤ ‖x‖ → g x = 0) ∧
      (∀ q : ℕ, q ≤ 4 → ∀ x, ‖iteratedFDeriv ℝ q g x‖ ≤ 1) ∧
      (∀ i a z, |second n (samples s f) i a z - derivative n g i a z| ≤ 3 * (n:ℝ)⁻¹) := by
  have hn' : 0 < n := by omega
  obtain ⟨hs',hc,hu,_⟩ := scale_floor hn hs
  obtain ⟨g,hg,hb,he⟩ := rescale hf hc hu (by positivity : 0 < (n:ℝ)⁻¹^3)
  have he' (z : Site) : |samples s f z - (g ∘ Stress.position (mesh n)) z| ≤ (n:ℝ)⁻¹^3 := by
    have hp : ((n:ℝ)/s) • Stress.position (mesh n) z = (fun i => (z i:ℝ)/s) := by
      funext i
      rw [Pi.smul_apply,Stress.position,mesh_val hn',smul_eq_mul]
      field_simp
    simpa only [samples,Function.comp_apply,hp] using he (Stress.position (mesh n) z)
  refine ⟨g,hg,hb,fun i a z => ?_⟩
  have hd := diff_close hn' (diff_close hn' he' i) a z
  have ht := second_bound hn' (hb 3 (by decide)) i a z
  refine (abs_sub_le _ _ _).trans ((add_le_add hd ht).trans_eq ?_)
  field_simp
  ring

theorem column_error {g : RealTest}
    (he : ∀ i a z, |second n w i a z - derivative n g i a z| ≤ 3 * (n:ℝ)⁻¹)
    (i j : Fin 3) (z : Site) (a b : Fin 3) :
    |(column (second n w) i j - column (derivative n g) i j) z a b| ≤ 6 * (n:ℝ)⁻¹ := by
  have h (i j : Fin 3) : |(if b = j then second n w i a z else 0) -
      (if b = j then derivative n g i a z else 0)| ≤ 3 * (n:ℝ)⁻¹ := by
    split
    · exact he i a z
    rw [sub_zero,abs_zero]
    positivity
  rw [Pi.sub_apply,Matrix.sub_apply,column,column,Matrix.of_apply,Matrix.of_apply,
    sub_sub_sub_comm]
  exact (abs_sub ..).trans ((add_le_add (h i j) (h j i)).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Lattice
