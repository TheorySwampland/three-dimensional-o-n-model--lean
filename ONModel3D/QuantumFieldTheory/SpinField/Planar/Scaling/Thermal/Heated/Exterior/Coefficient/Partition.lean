module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Coefficient.Partition.Moment

/-!
# Finite vacuum subtraction on separated meshes

Cumulants and the truncated vacuum exponential use the same label
partitions on both meshes. After integrating the Wick polynomial,
the remaining products involve only vacuum and mixed subwords.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Coefficient

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram (LatticeBond)
open Dose.Forest (thermal)
open scoped Topology

open Dose.Cumulant Dose.Forest
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition

namespace Partition

variable {ν : State} {S : LatticeFamily} {p : RealTest}
    {u v : ℕ → ℕ} {hu : ∀ i, 0 < u i} {hv : ∀ i, 0 < v i}
    {k n : ℕ} {Y : Config 2 n} {j : Fin n → Fin 3}
    {X : Config 2 (k+k)} {M : ℕ}

private theorem shared_block (h : Separated ν S p u hu v hv) (M : ℕ)
    (hY : Function.Injective Y) (hy : ∀ i, ‖Y i‖ ≠ (M:ℝ)+1)
    (j : Fin n → Fin 3) (B : Finset (Fin n)) :
    Shared u hu v hv Y j (fun R _ x => Dose.Cumulant.block ν (Unit.T ν) (M+1) R x B) := by
  unfold Dose.Cumulant.block cumul loga
  refine Shared.sum Finset.univ fun π => (Shared.const _).mul ?_
  exact Shared.prod π.parts (vacuum_moment h M hY hy j)

private theorem shared_factor (h : Separated ν S p u hu v hv) (M : ℕ)
    (hY : Function.Injective Y) (hy : ∀ i, ‖Y i‖ ≠ (M:ℝ)+1)
    (j : Fin n → Fin 3) (B : Finset (Fin n)) :
    Shared u hu v hv Y j (fun R _ x =>
      expo (-Dose.Cumulant.truncate 12 (Dose.Cumulant.block ν (Unit.T ν) (M+1) R x)) B) := by
  unfold expo
  refine Shared.sum Finset.univ fun π => Shared.prod π.parts fun A => ?_
  simp only [Series.neg_apply,Dose.Cumulant.truncate,Series.cut]
  by_cases ha : A.card ≤ 12
  · simp only [ite_eq_left ha]
    exact (shared_block h M hY hy j A).neg
  simp only [ite_eq_right ha]
  exact Shared.const _

private theorem expand (ν : State) (S : LatticeFamily) (p : RealTest) (M R : ℕ)
    (hr : 0 < R) (X : Config 2 (k+k)) (x : Fin n → LatticeBond) :
    kernel ν S p M R hr X x =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset, reading ν S p M X s R hr x *
        expo (-Dose.Cumulant.truncate 12 (Dose.Cumulant.block ν (Unit.T ν) (M+1) R x)) (Finset.univ \ s) := by
  unfold kernel corrected wick
  simp only [Series.mul_apply,power,Finset.sum_mul]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun s _ => ?_
    simp_rw [mul_right_comm _ (expo _ _)]
    exact integral_mul_const _ _
  intro s _
  refine (Continuous.integrable_of_hasCompactSupport ?_ (.of_compactSpace _))
  exact ((continuous_finsetProd _ fun _ _ => continuous_thermal _ _ _ _ _).mul
    continuous_const).mul (continuous_insertion ν S p R hr X)

theorem same (h : Separated ν S p u hu v hv) (M : ℕ)
    (hi : Function.Injective X) (hx : ∀ i, ‖X i‖ < 1)
    (hY : Function.Injective Y) (hd : ∀ i l, Y i ≠ X l)
    (hy : ∀ i, ‖Y i‖ ≠ (M:ℝ)+1) (j : Fin n → Fin 3) :
    ∃ c : ℝ, (∀ x, marks u hu x Y j →
      Tendsto (fun i => kernel ν S p M (u i) (hu i) X (x i)) atTop (𝓝 c)) ∧
      (∀ x, marks v hv x Y j →
        Tendsto (fun i => kernel ν S p M (v i) (hv i) X (x i)) atTop (𝓝 c)) := by
  change Shared u hu v hv Y j (fun R hr x => kernel ν S p M R hr X x)
  simp_rw [expand]
  exact Shared.sum _ fun s => (subword h M hi hx hY hd hy j s).mul
    (shared_factor h M hY hy j _)

end Partition
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Coefficient
end
