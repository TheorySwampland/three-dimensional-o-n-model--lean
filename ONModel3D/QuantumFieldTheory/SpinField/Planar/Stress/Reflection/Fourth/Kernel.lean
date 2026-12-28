module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Record
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
import Mathlib.Tactic.Positivity

/-! # The conditional probability of a two-coordinate bond table -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Construction StatisticalMechanics NonGaussian MeasureTheory Filter
open scoped Topology

namespace Arm

open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds)

open StatisticalMechanics.PhaseDiagram

variable {A : Finset Site}

theorem opening_nonneg (i : Fin 2) (e : LatticeBond) (σ : SpinConfiguration 2) :
    0 ≤ opening i e σ := by
  rw [opening, sub_nonneg, Real.exp_le_one_iff, neg_nonpos]
  exact mul_nonneg (mul_nonneg zero_le_two NonGaussian.Threshold.betaChi_pos.le)
    (le_max_right _ _)

theorem opening_le_one (i : Fin 2) (e : LatticeBond) (σ : SpinConfiguration 2) :
    opening i e σ ≤ 1 := sub_le_self _ (Real.exp_pos _).le

theorem continuous_opening (i : Fin 2) (e : LatticeBond) : Continuous (opening i e) := by
  unfold opening
  fun_prop

theorem kernel_nonneg (ω : BondState A) (σ : SpinConfiguration 2) : 0 ≤ kernel ω σ :=
  Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ =>
    ite_nonneg (opening_nonneg _ _ _) (sub_nonneg.mpr (opening_le_one _ _ _))

theorem continuous_kernel (ω : BondState A) : Continuous (kernel ω) := by
  refine continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun e _ => ?_
  by_cases he : ω i e = true
  · simp only [ite_eq_left he]
    exact continuous_opening _ _
  · simp only [ite_eq_right he]
    exact continuous_const.sub (continuous_opening _ _)

private theorem sum_choice {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (f : ι → κ → ℝ) :
    (∑ g : ι → κ, ∏ i, f i (g i)) = ∏ i, ∑ k, f i k := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem sum_kernel (A : Finset Site) (σ : SpinConfiguration 2) :
    ∑ ω : BondState A, kernel ω σ = 1 := by
  let f (i : Fin 2) (e : ↥(internalBonds A)) (b : Bool) :=
    if b then opening i e.val σ else 1 - opening i e.val σ
  change (∑ ω : BondState A, ∏ i, ∏ e, f i e (ω i e)) = 1
  rw [sum_choice (κ := ↥(internalBonds A) → Bool) (fun i g => ∏ e, f i e (g e))]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [sum_choice (f i)]
  refine Finset.prod_eq_one fun e _ => ?_
  simp [f]

theorem kernel_support (ω : BondState A) : DependsOn (kernel ω) (A : Set Site) := by
  intro σ τ he
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun e _ => ?_
  obtain ⟨hx, hy⟩ := XY.Current.mem_internal.mp e.property
  simp only [opening, he _ hx, he _ hy]

end Arm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
