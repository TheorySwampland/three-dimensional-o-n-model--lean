module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Lattice.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Linear.Reading
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Move both differences to the test. The two signs cancel and the only
remaining factor is the square of the scale divided by its floor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Lattice

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction
open Selection.Observation.Estimate.Discrete (Raw vector diff shift_sum)
open Displacement (step central divergence)
open QFTInfra.LatticeMaximalCorrelation (shift shift_smul shift_sub shift_shift)
open Response (mesh mesh_val)
open Linear (read)
open Stress (Tensor)

variable {n : ℕ} {s : ℝ} {f : Point 2 → ℝ} {w : Site → ℝ}

def samples (s : ℝ) (f : Point 2 → ℝ) (z : Site) := f (fun i => (z i:ℝ)/s)

theorem samples_support (hs : 0 < s) (hf : Test f) (z : Site) (hz : z ∉ box ⌊s⌋₊) :
    samples s f z = 0 := by
  by_contra h
  have h' : (fun i => (z i:ℝ)/s) ∈ Function.support f := h
  have he := hf.support (subset_tsupport f h')
  rw [Metric.mem_ball,dist_zero_right] at he
  refine hz ?_
  rw [mem_box_norm,pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]
  intro i
  have ht := (norm_le_pi_norm (fun j => (z j:ℝ)/s) i).trans he.le
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hs,div_le_one hs] at ht
  rw [Int.norm_eq_abs,← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast,
    Nat.cast_le,Nat.le_floor_iff hs.le]
  simpa only [← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast] using ht

def second (n : ℕ) (w : Site → ℝ) (i a : Fin 3) :=
  diff (mesh n) a (diff (mesh n) i w)

def column (L : Fin 3 → Fin 3 → Site → ℝ) (i j : Fin 3) (z : Site) : Tensor :=
  Matrix.of fun a b => (if b = j then L i a z else 0) - (if b = i then L j a z else 0)

def row (n : ℕ) (U : Raw) (L : Fin 3 → Fin 3 → Site → ℝ) (i j : Fin 3) : Observable :=
  ∑ a, pair (3*n) (L i a) (fun σ => U σ a j)

theorem read_column (n : ℕ) (U : Raw) (L : Fin 3 → Fin 3 → Site → ℝ) (i j : Fin 3) :
    read n U (column L i j) = row n U L i j - row n U L j i := by
  funext σ
  simp only [Linear.read,row,pair,Finset.sum_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    QFTInfra.LatticeMaximalCorrelation.shift,Function.comp_apply,contraction,column,Matrix.of_apply,
    sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  exact congrArg₂ (· - ·) Finset.sum_comm Finset.sum_comm

private theorem pair_divergence (hn : 0 < n) (hw : ∀ z, z ∉ box n → w z = 0)
    (U : Raw) (i j : Fin 3) :
    pair (n+1) (diff (mesh n) i w) (divergence U j) =
      -(n:ℝ)⁻¹ • row n U (second n w) i j := by
  rw [divergence,pair_sum,row,Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ => pair_central hn
    (diff_support _ _ hw le_rfl) (by omega) _ a

theorem pair_grad_vector (hn : 0 < n) (hw : ∀ z, z ∉ box n → w z = 0)
    (U : Raw) (i j : Fin 3) (a : Spacing) (ha : a.val⁻¹ = s) (hs : 0 < s) :
    (s⁻¹^3) • pair n w (grad s (vector a U j) i) =
      (s/n)^2 • row n U (second n w) i j := by
  rw [grad,pair_smul,pair_central hn hw le_rfl,vector,ha,pair_smul,pair_divergence hn hw]
  simp only [smul_smul]
  exact congrArg (· • row n U (second n w) i j) (by field_simp)

/-- Exact lattice integration by parts at nonintegral scale. -/
theorem smear_curl (hs : 0 < s) (hn : 0 < ⌊s⌋₊) (hf : Test f) (U : Raw)
    (a : Spacing) (ha : a.val⁻¹ = s) (i j : Fin 3) :
    smear s f (curl s (vector a U) i j) =
      (s/⌊s⌋₊)^2 • read ⌊s⌋₊ U (column (second ⌊s⌋₊ (samples s f)) i j) := by
  change s⁻¹^3 • pair ⌊s⌋₊ (samples s f) (curl s (vector a U) i j) = _
  rw [curl,pair_sub,smul_sub,pair_grad_vector hn (samples_support hs hf) _ _ _ _ ha hs,
    pair_grad_vector hn (samples_support hs hf) _ _ _ _ ha hs,read_column,smul_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Lattice
end
