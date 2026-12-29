module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Grid
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # Linear time filters with finite support and analytic cancellation -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab

/-- A coefficient bound for a finite time filter and its analytic cancellation
at the specified relative radius. -/
structure Cancellation (m H : ℕ) (p : (ℤ → ℂ) →ₗ[ℂ] ℂ) : Prop where
  bound : ∀ (f : ℤ → ℂ) (B : ℝ), 0 ≤ B →
    (∀ j : ℤ, j.natAbs ≤ 100*m → ‖f j‖ ≤ B) → ‖p f‖ ≤ Real.exp (310*m)*B
  analytic : ∀ f : ℤ → ℂ,
    Samples (100*m) (Real.exp m) (Real.exp (-(4000*(H : ℝ)))) f →
      ‖p f‖ ≤ Real.exp (-3600*m)

namespace Cancellation

variable {m H : ℕ} {p : (ℤ → ℂ) →ₗ[ℂ] ℂ}

/-- The offsets visible to a time filter. -/
def offsets (m : ℕ) : Finset ℤ := Finset.Icc (-(100*m : ℤ)) (100*m : ℤ)

@[simp] theorem mem_offsets {j : ℤ} : j ∈ offsets m ↔ j.natAbs ≤ 100*m := by
  rw [offsets, Finset.mem_Icc]
  omega

theorem finite_sum (hc : Cancellation m H p) (f : ℤ → ℂ) :
    p f = ∑ j ∈ offsets m, p (Pi.single j 1) * f j := by
  let g : ℤ → ℂ := ∑ j ∈ offsets m, (f j) • Pi.single j 1
  have hg (j : ℤ) (hj : j.natAbs ≤ 100*m) : g j = f j := by
    have hj' : j ∈ offsets m := mem_offsets.mpr hj
    simp only [g, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    rw [Finset.sum_eq_single_of_mem j hj']
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
  have hp : p (f-g) = 0 := by
    have h := hc.bound (f-g) 0 le_rfl fun j hj => by simp [hg j hj]
    exact norm_eq_zero.mp (le_antisymm (by simpa only [mul_zero] using h) (norm_nonneg _))
  rw [map_sub, sub_eq_zero] at hp
  calc
    p f = p g := hp
    _ = _ := by
      change p (∑ j ∈ offsets m, f j • Pi.single j 1) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]

open Polynomial

theorem signed_polynomial_row (hc : Cancellation m H p) (P : ℤ → Polynomial ℂ) {N : ℕ}
    (hP : ∀ j, (P j).natDegree ≤ N) :
    ∃ Q : Polynomial ℂ, Q.natDegree ≤ N ∧
      ∀ z, Q.eval z = p (fun j => (P j).eval z) := by
  refine ⟨∑ j ∈ offsets m, (p (Pi.single j 1)) • P j, ?_, ?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_smul_le _ _).trans (hP j)
  · intro z
    rw [finite_sum hc]
    simp only [eval_finsetSum, smul_eq_C_mul, eval_mul, eval_C]

end Cancellation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab
end
