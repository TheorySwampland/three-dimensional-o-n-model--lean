module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Summation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Factor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Finite lattice pairings. A centered difference moves from a translated
observable to its weight with one minus sign and one layer of support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Lattice

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction
open Selection.Observation.Estimate.Discrete (Raw vector diff shift_sum)
open Displacement (step central divergence)
open QFTInfra.LatticeMaximalCorrelation (shift shift_smul shift_sub shift_shift)
open Response (mesh mesh_val)

def pair (m : ℕ) (w : Site → ℝ) (X : Observable) : Observable :=
  ∑ z ∈ box m, w z • shift z X

variable {w : Site → ℝ} {n m r : ℕ}

theorem pair_smul (m : ℕ) (w : Site → ℝ) (X : Observable) (c : ℝ) :
    pair m w (c • X) = c • pair m w X := by
  simp only [pair,shift_smul,Finset.smul_sum,smul_comm c]

theorem pair_sub (m : ℕ) (w : Site → ℝ) (X Y : Observable) :
    pair m w (X - Y) = pair m w X - pair m w Y := by
  simp only [pair,shift_sub,smul_sub,Finset.sum_sub_distrib]

theorem pair_sum (m : ℕ) (w : Site → ℝ) (X : Fin 3 → Observable) :
    pair m w (∑ i, X i) = ∑ i, pair m w (X i) := by
  simp only [pair,QFTInfra.LatticeMaximalCorrelation.shift_sum,Finset.smul_sum]
  exact Finset.sum_comm

theorem diff_support (a : Spacing) (i : Fin 3) (hw : ∀ z, z ∉ box m → w z = 0)
    (hr : m+1 ≤ r) (z : Site) (hz : z ∉ box r) :
    diff a i w z = 0 := by
  have h : ‖step i‖ ≤ 1 := by simpa using mem_box_norm.mp (Displacement.step_mem i)
  have h₁ : z + step i ∉ box m := by
    intro hi
    apply hz
    rw [mem_box_norm]
    have h' := norm_sub_le (z + step i) (step i)
    rw [add_sub_cancel_right] at h'
    exact h'.trans ((add_le_add (mem_box_norm.mp hi) h).trans (by exact_mod_cast hr))
  have h₂ : z - step i ∉ box m := by
    intro hi
    apply hz
    rw [mem_box_norm]
    have h' := norm_add_le (z - step i) (step i)
    rw [sub_add_cancel] at h'
    exact h'.trans ((add_le_add (mem_box_norm.mp hi) h).trans (by exact_mod_cast hr))
  rw [diff,hw _ h₁,hw _ h₂,sub_self,mul_zero]

theorem pair_grad (hn : 0 < n) (hw : ∀ z, z ∉ box m → w z = 0)
    (hr : m+1 ≤ r) (X : Observable) (i : Fin 3) :
    pair m w (grad n X i) = -pair r (diff (mesh n) i w) X := by
  have hf : (Function.support w).Finite :=
    (box m).finite_toSet.subset fun z hz => Classical.byContradiction fun h => hz (hw z h)
  funext σ
  let Y (z : Site) := shift z X σ
  have h := (shift_sum (mesh n) i hf Y).tsum_eq
  rw [tsum_eq_sum (s := box r) (fun z hz => by
    rw [diff_support _ _ hw hr z hz,zero_mul]),
    tsum_eq_sum (s := box m) (fun z hz => by rw [hw z hz,zero_mul])] at h
  have hd (z : Site) : shift z (grad n X i) σ = diff (mesh n) i Y z := by
    rw [grad_apply,shift_smul,shift_sub,shift_shift,shift_shift,diff,mesh_val hn,inv_inv,
      ← sub_eq_add_neg]
    rfl
  simp only [pair,Pi.neg_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hd]
  simpa only [neg_neg] using congrArg Neg.neg h.symm

theorem pair_central (hn : 0 < n) (hw : ∀ z, z ∉ box m → w z = 0)
    (hr : m+1 ≤ r) (X : Observable) (i : Fin 3) :
    pair m w (central i X) = -(n:ℝ)⁻¹ • pair r (diff (mesh n) i w) X := by
  have h := pair_grad hn hw hr X i
  rw [grad,pair_smul] at h
  rw [neg_smul,← smul_neg,← h,inv_smul_smul₀ (by positivity : (n:ℝ) ≠ 0)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Lattice
end
