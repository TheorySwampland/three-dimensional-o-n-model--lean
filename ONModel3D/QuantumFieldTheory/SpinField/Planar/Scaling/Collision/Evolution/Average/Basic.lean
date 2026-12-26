module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Average.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Linear.Basic

/-! A positive average preserves constants and bounds that hold on
its support. A second averaging step may depend on the first stack. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution

open Collision.Ring (Stack)

theorem average_pure (S : Stack) : Average (Cloud.pure S) where
  nonneg := Finsupp.single_nonneg.mpr zero_le_one
  mass := Cloud.sum_pure S _

variable {D : Ensemble}

theorem Average.const (h : Average D) (c : ℝ) : Cloud.sum D (fun _ => c) = c := by
  simpa only [one_mul, h.mass] using Cloud.sum_mul D (fun _ => 1) c

theorem Average.mono (h : Average D) {f g : Stack → ℝ} (he : ∀ S ∈ D.support, f S ≤ g S) :
    Cloud.sum D f ≤ Cloud.sum D g :=
  Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (he S hS) (h.nonneg S)

theorem Average.bound (h : Average D) {f g : Stack → ℝ} {ε : ℝ}
    (he : ∀ S ∈ D.support, |f S - g S| ≤ ε) :
    |Cloud.sum D f - Cloud.sum D g| ≤ ε := by
  rw [← Cloud.sum_sub_fun, abs_le]
  exact ⟨(h.const (-ε)).symm.trans_le (h.mono fun S hS => (abs_le.mp (he S hS)).1),
    (h.mono fun S hS => (abs_le.mp (he S hS)).2).trans_eq (h.const ε)⟩

theorem Average.act (h : Average D) {f : Stack → Ensemble}
    (hf : ∀ S ∈ D.support, Average (f S)) : Average (Cloud.act f D) where
  nonneg := by
    intro T
    simp only [Cloud.act, Finsupp.zero_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      smul_eq_mul]
    exact Finset.sum_nonneg fun S hS => mul_nonneg (h.nonneg S) ((hf S hS).nonneg T)
  mass := by
    rw [Cloud.sum_act]
    refine Eq.trans ?_ h.mass
    exact Finset.sum_congr rfl fun S hS => congrArg (fun x => D S * x) (hf S hS).mass

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution
