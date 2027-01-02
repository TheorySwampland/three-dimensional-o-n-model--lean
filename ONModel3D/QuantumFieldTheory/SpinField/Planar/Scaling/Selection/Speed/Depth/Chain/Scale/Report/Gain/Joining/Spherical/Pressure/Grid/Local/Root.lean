module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry.Neighborhood
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry.Move
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single geometric envelope pays for every connected support at a
prescribed cell, uniformly in the total number of cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Local

open Finset Reference Atlas Pressure.Geometry
open Real (exp)
open scoped Classical

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A} {ξ₀ τ r B R C : ℝ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

open Shield.Frontier.Letter (Anchored)
open Fusion (anchored_price componentCost)

def Summation (ha : 0 ≤ A) (ξ₀ : ℝ) : Prop :=
  0 < ξ₀ ∧ ∀ n > 0, ∀ x : Cell n,
    ∑ i ∈ active n A ha with x ∈ i, ξ₀^i.card ≤ 1

theorem summation (ha : 0 ≤ A) : ∃ ξ₀, Summation ha ξ₀ := by
  obtain ⟨M,hM⟩ := neighborhood A
  let v := 1/((M:ℝ)+2)
  have hv : 0 < v := by unfold v; positivity
  have h₂ : 2*v ≤ 1 := by
    rw [show v = 1/((M:ℝ)+2) from rfl,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [Nat.cast_nonneg (α := ℝ) M]
  let u := v/exp 2
  have hu : 0 < u := div_pos hv (Real.exp_pos _)
  refine ⟨u,hu,fun n hn x => ?_⟩
  let H := contact n A ha
  let w : Cell n → ℝ := fun _ => u
  let d : Cell n → ℕ := fun _ => 1
  have h : Anchored univ {x} (H.contact univ) w d v v := by
    let _ : DecidableEq (Cell n) := fun _ _ => Classical.propDecidable _
    exact {
      X := Cell n
      sites := fun y => {y}
      contact := zone A
      start := {x}
      roots := fun i hi => ⟨i,(mem_inter.mp hi).2,mem_singleton_self _⟩
      next := fun i _ j hj => ⟨j,mem_zone (mem_filter.mp hj).2,mem_singleton_self _⟩
      inside := fun _ _ => subset_univ _
      budget := by
        intro y
        rw [sum_filter,sum_eq_single_of_mem y (mem_univ _)]
        · rw [ite_eq_left (mem_singleton_self y)]
          change v/exp 2 * exp (2*((1:ℕ):ℝ)) ≤ v
          rw [Nat.cast_one,mul_one,div_mul_cancel₀ _ (Real.exp_pos _).ne']
        exact fun z _ hz => ite_eq_right (fun hy => hz (mem_singleton.mp hy).symm)
      capacity := by
        intro i _
        refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hM n hn i)) hv.le).trans ?_
        change (M:ℝ)*(1/((M:ℝ)+2)) ≤ ((1:ℕ):ℝ)
        rw [Nat.cast_one,← mul_div_assoc,div_le_iff₀ (by positivity)]
        linarith
      initial := by rw [card_singleton,Nat.cast_one,one_mul] }
  refine le_trans ?_ ((anchored_price (fun _ => hu.le) hv.le
    (by linarith only [h₂,hv]) h).trans h₂)
  refine le_trans (sum_le_sum (g := componentCost w d) ?_) ?_
  · intro i _
    rw [componentCost]
    change u^i.card ≤ (∏ _ ∈ i, u) * _
    rw [prod_const]
    exact le_mul_of_one_le_right (pow_nonneg hu.le _) (Real.one_le_exp (by positivity))
  refine le_of_eq (sum_congr ?_ fun _ _ => rfl)
  ext i
  simp [active,H]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Local
end
