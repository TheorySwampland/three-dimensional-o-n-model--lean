module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Lattice.Approximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Moving the tensor on a fixed real wall costs only its normalized
entry price. Both differences stay on the compactly supported test. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Lattice

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction
open Selection.Observation.Estimate.Discrete (Raw vector diff shift_sum)
open Displacement (step central divergence)
open QFTInfra.LatticeMaximalCorrelation (shift shift_smul shift_sub shift_shift)
open Response (mesh mesh_val)
open Selection.Observation.Estimate.Discrete.Common
open OrderedPhase.Wick (axisDerivative)
open Linear (Entries)
open Filter

variable {n : ℕ} {s : ℝ} {f : Point 2 → ℝ}

private theorem column_bound (hf : Test f) (hn : 2 ≤ n) (hs : ⌊s⌋₊ = n) (i j : Fin 3)
    (z : Site) (a b : Fin 3) :
    |column (second n (samples s f)) i j z a b| ≤ 8 := by
  obtain ⟨g,_,hb,he⟩ := approximate hf hn hs
  have hd (k : Fin 3) : |derivative n g k a z| ≤ 1 := by
    let p := Stress.position (mesh n) z
    have h := (Stokes.axis_bound (axisDerivative k g) a 0 p).trans
      ((Stokes.axis_bound g k 1 p).trans (hb 2 (by decide) p))
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h
    exact h
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hv (k l : Fin 3) : |if b = l then second n (samples s f) k a z else 0| ≤ 4 := by
    split
    · have h := (abs_sub_le (second n (samples s f) k a z) (derivative n g k a z) 0)
      rw [sub_zero,sub_zero] at h
      linarith only [h,he k a z,hd k,inv_le_one_of_one_le₀ hn']
    norm_num
  rw [column,Matrix.of_apply]
  exact (abs_sub ..).trans ((add_le_add (hv i j) (hv j i)).trans_eq (by norm_num))

theorem transfer : ∃ C > (0:ℝ), ∀ᶠ n : ℕ in Filter.atTop, ∀ {s : ℝ} {a : Spacing}
    {U V : Raw} {e B D : ℝ}, ⌊s⌋₊ = n → a.val⁻¹ = s →
    Entries n V B → 0 ≤ D → Entries n (U-V) D → Curled s (vector a V) e →
    Curled s (vector a U) (e + C*D) := by
  obtain ⟨C,hC,hpr⟩ := Linear.read_price
  refine ⟨4*C*8,by positivity,?_⟩
  filter_upwards [hpr,Filter.eventually_ge_atTop 2] with n hpr' hn s a U V e B D hs ha hV hD hU hv
  obtain ⟨hs',_,_,hx⟩ := scale_floor hn hs
  have hw : 16*n ≤ ⌊16*s⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (by rw [← hs]; exact Nat.floor_le hs'.le) (by norm_num)
  intro f hf i j
  let T := column (second n (samples s f)) i j
  have he := hpr' (T := T) hw hD hU (by norm_num : (0:ℝ) ≤ 8)
    (fun z _ => column_bound hf hn hs i j z)
  have ht := prediction_add_le (hV.read_bounded T) (hU.read_bounded T) ⌊16*s⌋₊
  rw [Linear.read_sub,add_sub_cancel,← Linear.read_sub] at ht
  have hb := hv f hf i j
  rw [smear_curl hs' (by omega) hf V a ha,hs,prediction_smul,
    abs_of_nonneg (sq_nonneg _)] at hb
  rw [smear_curl hs' (by omega) hf U a ha,hs,prediction_smul,
    abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans ?_
  rw [mul_add]
  exact add_le_add hb ((mul_le_mul ((pow_le_pow_left₀ (by positivity) hx 2).trans_eq
    (by norm_num : (2:ℝ)^2 = 4)) he (prediction_nonneg ..) (by norm_num)).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Lattice
