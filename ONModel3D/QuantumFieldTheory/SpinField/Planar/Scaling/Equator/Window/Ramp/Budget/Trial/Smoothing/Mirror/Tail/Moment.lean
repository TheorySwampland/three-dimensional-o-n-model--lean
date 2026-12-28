module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Tail.Stage
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Charge
import Mathlib.Tactic.Linarith

/-! # One-patch exponential moments with both colors charged -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Tail

open NonGaussian Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap.Arm
open StatisticalMechanics StatisticalMechanics.PhaseDiagram MeasureTheory
open XY.Current (internalBonds)
open Classical

variable {A U B Λ : Finset Site} {ω : BondState A} {i : Fin 2} {x y : Site}

open Stress.Fixed.Gap.Arm.Tail (Stage)
open Stress.Fixed.Gap
open WallGate WallGate.Angle

variable {s : ℕ} {M : ℝ}

/-- If the whole inner set is a single good source patch, no
covering factor is needed. The exponential moment is at most two. -/
theorem one_color (ha : A ⊆ Λ) (hu : U ⊆ A)
    (hb : ∀ x ∈ A, x ∉ B → ∀ y ∈ Λ, dist x y ≤ 1 → y ∈ A)
    (hd : Disjoint U B) (hM : 1 ≤ M)
    (hp : ∀ V ⊆ A, UniformCross Λ (V ∩ U) (V ∩ B) (1 / (4*M))) (i : Fin 2) :
    (∑ ω : BondState A, M ^ (active U B ω i).card * Band.weight (Report.freeLaw Λ) ω) ≤ 2 := by
  obtain ⟨s,hs⟩ := (eventually_subset_box A).exists
  let m := full A B s i
  have hg : m.Good A Λ := full_good hs ha hb i
  let p := Band.weight (Report.freeLaw Λ) (A := A)
  have hn : 0 ≤ p := fun ω => Band.weight_nonneg _ _
  have hsmall : m.Small p M U := hg.small hd (zero_lt_one.trans_le hM) hp
  have hm : m.Moment p M U 2 := by
    simpa using Stage.Moment.cover hn hM ({()} : Finset Unit) (fun _ => U) (fun _ _ => hsmall)
  have ht := hm _ _ hg.valid
  dsimp only [p,m,full] at ht
  rw [Band.total,mul_one] at ht
  exact (Finset.sum_le_sum fun ω _ =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (active_le hs hu ω i))
      (Band.weight_nonneg _ _)).trans ht

theorem two_color (ha : A ⊆ Λ) (hu : U ⊆ A)
    (hb : ∀ x ∈ A, x ∉ B → ∀ y ∈ Λ, dist x y ≤ 1 → y ∈ A)
    (hd : Disjoint U B) (hM : 1 ≤ M)
    (hp : ∀ V ⊆ A, UniformCross Λ (V ∩ U) (V ∩ B) (1 / (4*M^2))) :
    (∑ ω : BondState A, M ^ count U B ω * ∫ σ, kernel ω σ ∂(XY.freeLaw betaChi Λ).toMeasure)
      ≤ 2 := by
  rw [XY.freeLaw,ContactGrid.aligned_exterior]
  let p := Band.weight (Report.freeLaw Λ) (A := A)
  let f := fun (ω : BondState A) i => M ^ (active U B ω i).card
  have h (i : Fin 2) : (∑ ω, (f ω i)^2 * p ω) ≤ 2 := by
    have ht := one_color ha hu hb hd (one_le_pow₀ hM (n := 2)) hp i
    simpa only [f,p,← pow_mul,mul_comm (2:ℕ)] using ht
  have hh (ω : BondState A) :
      M ^ count U B ω * p ω ≤ ((f ω 0)^2 * p ω + (f ω 1)^2 * p ω) / 2 := by
    rw [count,Fin.sum_univ_two,pow_add,← add_mul,mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (by
      change f ω 0 * f ω 1 ≤ _
      nlinarith only [sq_nonneg (f ω 0 - f ω 1)]) (Band.weight_nonneg _ _)
  refine (Finset.sum_le_sum fun ω _ => hh ω).trans ?_
  rw [← Finset.sum_div,Finset.sum_add_distrib]
  linarith only [h 0,h 1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Tail
end
