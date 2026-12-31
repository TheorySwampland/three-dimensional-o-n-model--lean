module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Definition
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Motion.Cost
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Path

/-! The separated pair and its motion each consume one quarter of the
error budget, for each of the two color assignments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic

open Filter MeasureTheory QuantumFieldTheory.SpinField
open Planar.Stress.Fixed.Shell (mirror)
open Planar.Stress.Fixed.Construction.Displacement.Fold (both_eq local_box local_skew pair skew)
open Planar.Scaling.Thermal
open Direction (weight_nonneg)

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem pairDetection (hν : Detect.Row β ν) (hm : Motion ν) (ht : Terminal β ν) :
    PairDetection β ν := by
  intro n η hη
  have hη' : 0 < η/4 := by positivity
  obtain ⟨z,hz,k,hk⟩ := ht n (η/4) hη'
  obtain ⟨j,C,hj⟩ := hm n z hz
  refine ⟨max (max k j) 6,C/(η/4),?_⟩
  filter_upwards [hk,hj] with r hr hr' s hs A hA hC he a b ha hb ho
  have h₁ := (Nat.mul_le_mul_right r (le_max_left (max k j) 6)).trans hs
  have h₂ := (Nat.mul_le_mul_right r (le_max_right (max k j) 6)).trans hs
  have h₃ : 3*r + 3*r ≤ s := by omega
  have h₄ := hr s ((Nat.mul_le_mul_right r (le_max_left k j)).trans h₁) A hA he
  have h₅ := hr' s ((Nat.mul_le_mul_right r (le_max_right k j)).trans h₁)
  have h₆ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hη').mp hC) (weight_nonneg ν true r s)
  have h (u v : ℕ) (hu : u ≤ n) (hv : v ≤ n) (huv : Odd (u+v)) :
      mirror ν (skew (pair ν (3*r) (3*r) u v)) s ≤ A * Direction.weight ν true r s * (η/2) := by
    refine (h₅ u v hu hv huv).trans ((add_le_add (h₄ u v hu hv huv) h₆).trans_eq ?_)
    ring
  rw [both_eq]
  refine (Detect.Displacement.add_le hν
    (local_box (local_skew ((Motion.local_pair ..).mono h₃)) ν)
    (local_box (local_skew ((Motion.local_pair ..).mono h₃)) ν)).trans ?_
  refine (add_le_add (h a b ha hb ho) (h b a hb ha (by rwa [add_comm]))).trans_eq ?_
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic
end
