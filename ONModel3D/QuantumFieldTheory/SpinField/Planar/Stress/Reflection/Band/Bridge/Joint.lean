module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Bridge.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Bridge.Fiber
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Sign

/-! Disjoint crossing estimates for any finite ambient volume containing the observation window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Bridge

open Construction StatisticalMechanics Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds)
open scoped Topology

open Band.Path Construction.WallGate
open StatisticalMechanics.PhaseDiagram.XY.Current (mem_internal internal_mono)

open Classical
variable {r : Region} {δ : ℝ}

theorem many_of_onePair (h : OnePair (A r) (S r) (T r) δ) (hδ : 0 ≤ δ) :
    Many (law r) (A r) r.s r.L δ := by
  intro ρ l hl
  rw [record_sum, mass, record_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun τ _ => ?_
  by_cases hτ : recState τ = ρ
  · simp only [Finset.mem_filter, local_mem, hτ, true_and, Finset.filter_true]
    rw [← hτ]
    exact group_bound τ h hδ hl
  simp [local_mem, hτ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Bridge

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band

open Construction.WallGate StatisticalMechanics NonGaussian

/-- The interior graph may be arbitrary inside the inner wall.
The bound is uniform in every finite ambient volume containing it. -/
theorem many {s L : ℕ} {A D : Finset Site} {δ : ℝ} (hs : 1 ≤ s) (hL : 64 * s ≤ L)
    (hb : A ⊆ box L) (ha : box L \ box (s - 1) ⊆ A) (hd : A ⊆ D)
    (hδ : 0 ≤ δ) (hc : Angle.UniformCross A (A ∩ box (2*s)) (A \ box (L/2-1)) δ) :
    Many (volumeLaw betaChi D 0 (exterior 0)) A s L (2*δ) := by
  let r : Bridge.Region := ⟨s,L,A,D,hs,hL,hb,ha,hd⟩
  exact Bridge.many_of_onePair (r := r)
    (onePair Finset.inter_subset_left Finset.sdiff_subset (Bridge.disjoint r) hc)
    (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band
end
