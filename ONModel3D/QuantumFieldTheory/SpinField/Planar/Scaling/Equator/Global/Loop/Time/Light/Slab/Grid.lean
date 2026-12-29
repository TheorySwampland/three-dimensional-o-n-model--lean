module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Sample.Analytic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-! # Extracting a signed time row through an auxiliary lattice coordinate -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab

open Frequency Polynomial

/-- A single family of integer samples obtained from a tilted or ordinary
slab. Its radius may depend on all the parameters held fixed. -/
def Samples (n : ℕ) (B q : ℝ) (f : ℤ → ℂ) : Prop :=
  ∃ (R : ℝ) (g : ℂ → ℂ), 0 < R ∧ n ≤ q*R ∧
    DiffContOnCl ℂ g (Metric.ball 0 R) ∧
    (∀ z ∈ Metric.sphere (0 : ℂ) R, ‖g z‖ ≤ B) ∧
    ∀ j : ℤ, j.natAbs ≤ n → f j = g j

def weight (m : ℕ) : ℝ := 8*(mass+1)*Real.exp (309*m)

theorem weight_pos (m : ℕ) : 0 < weight m := by
  have := mass_pos
  unfold weight
  positivity

variable {n m : ℕ} {f : ℤ → ℂ} {B q : ℝ}

theorem Samples.approximate (h : Samples n B q f) (hq₀ : 0 ≤ q) (hq : q ≤ 1/2)
    (m : ℕ) : ∃ P : Polynomial ℂ, P.natDegree ≤ m ∧
      ∀ j : ℤ, j.natAbs ≤ n → ‖f j - P.eval (j:ℂ)‖ ≤ 2*B*q^(m+1) := by
  obtain ⟨R,g,hR,hr,hg,hB,hf⟩ := h
  obtain ⟨P,hP,herr⟩ := analytic_polynomial hR hg hB hq₀ hq m
  refine ⟨P,hP,fun j hj => ?_⟩
  rw [hf j hj]
  apply herr
  rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact le_trans (by exact_mod_cast hj) hr

theorem Samples.cancel (h : Samples (100*m) B q f) (hq₀ : 0 ≤ q) (hq : q ≤ 1/2)
    (odd : Bool) : ‖signed odd m f‖ ≤ weight m * (2*B*q^(m+1)) := by
  obtain ⟨P,hP,herr⟩ := h.approximate hq₀ hq m
  refine signed_bound odd m f P (hP.trans (by omega)) 1 ?_
  simpa only [one_mul] using herr

theorem signed_le (odd : Bool) (m : ℕ) (f : ℤ → ℂ)
    (h : ∀ j : ℤ, j.natAbs ≤ 100*m → ‖f j‖ ≤ B) :
    ‖signed odd m f‖ ≤ weight m * B := by
  refine signed_bound odd m f 0 (by simp) 1 ?_
  simpa only [eval_zero, sub_zero] using h

theorem signed_sub (odd : Bool) (m : ℕ) (f g : ℤ → ℂ) :
    signed odd m (f-g) = signed odd m f - signed odd m g := by
  simp only [signed, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  abel

theorem signed_polynomial_row (odd : Bool) (m : ℕ) (P : ℤ → Polynomial ℂ)
    (hP : ∀ j : ℤ, (P j).natDegree ≤ n) :
    ∃ Q : Polynomial ℂ, Q.natDegree ≤ n ∧
      ∀ z, Q.eval z = signed odd m (fun j => (P j).eval z) := by
  refine ⟨∑ j ∈ Finset.range (100*m+1), (test odd m).coeff j •
    (P j - phase odd • P (-(j:ℤ))), ?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_smul_le _ _).trans ?_
    exact (natDegree_sub_le _ _).trans (max_le (hP _) ((natDegree_smul_le _ _).trans (hP _)))
  · intro z
    simp only [signed, eval_finsetSum, smul_eq_C_mul, eval_mul, eval_C, eval_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab
end
