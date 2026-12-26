module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Average.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Definition

/-! Evaluation commutes with uniform averaging over a finite family
of radii. Coincident stacks contribute with their full multiplicity. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution

open Collision.Ring (Stack)

theorem sum_average (B : Finset ℝ) (f : ℝ → Ensemble) (g : Stack → ℝ) :
    Cloud.sum (average B f) g = Lower.mean B (fun r => Cloud.sum (f r) g) := by
  rw [average, Cloud.sum_smul, inv_mul_eq_div, Lower.mean]
  exact congrArg (fun x : ℝ => x / B.card)
    (Finsupp.sum_finsetSum_index (s := B) (g := f) (h := fun S c => c * g S)
      (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)).symm

variable {B : Finset ℝ} {f : ℝ → Ensemble}

theorem average_mem {S : Stack} (hs : S ∈ (average B f).support) :
    ∃ r ∈ B, S ∈ (f r).support := by
  rw [average] at hs
  have hh := Finsupp.support_smul hs
  rw [Finsupp.mem_support_iff, Finsupp.finsetSum_apply] at hh
  obtain ⟨r,hr,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hh
  exact ⟨r,hr,Finsupp.mem_support_iff.mpr he⟩

theorem average_of_average (hp : 0 < B.card) (h : ∀ r ∈ B, Average (f r)) :
    Average (average B f) where
  nonneg := by
    intro S
    rw [Finsupp.zero_apply, average, Finsupp.smul_apply, smul_eq_mul, Finsupp.finsetSum_apply]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun r hr => (h r hr).nonneg S)
  mass := by
    rw [sum_average, Lower.mean, Finset.sum_congr rfl (fun r hr => (h r hr).mass),
      Finset.sum_const, nsmul_eq_mul, mul_one, div_self (Nat.cast_pos.mpr hp).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution
