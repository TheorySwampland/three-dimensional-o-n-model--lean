module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Outer.Radii

/-! The signed exterior estimate holds uniformly in the inner
reading at each sufficiently fine mesh. This allows the inner
preparation to depend on a separate index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open StatisticalMechanics PhaseDiagram
open Detection.Positive Detection.Positive.Cross
open Positive.Cross.Signed (Sector Label)
open Selection.Threshold (Fiber)
open Critical Uniqueness
open QFTInfra.Foundation
open Recovery (location)
open Wall.Separation (Window)
open Collar (table)
open Metric (ball)
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open PhaseDiagram.XY (freeState)
open Stress.Fixed (IsBoundedObservable prediction prediction_smul)
open Equator.Rigid (Measured)
open Selection.Network.Eliminate (sampleMesh radius_limit)
open Selection.Network.Eliminate.Origin (Middle Signed)
open Selection.Network.Eliminate.Origin.Cap
open scoped Classical Topology

namespace Outer

variable {ν : ProbabilityMeasure Patch.Spin} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {t w s r δ : ℝ}
    {d b C : ℝ} {n N : ℕ → ℕ}
variable {M ε : ℝ}

open Selection.Network.Eliminate.Wall renaming Test → InnerReading
open Selection.Network.Eliminate.Origin.Cube (l2)

private theorem witness (hM : 0 ≤ M) (n : ℕ) (P : InnerReading n → Prop) :
    ∃ X : InnerReading n, prediction X.val n ≤ M ∧
      (P X → ∀ Y : InnerReading n, prediction Y.val n ≤ M → P Y) := by
  by_cases h : ∀ Y : InnerReading n, prediction Y.val n ≤ M → P Y
  · refine ⟨0,?_,fun _ => h⟩
    have he := prediction_smul 0 (0 : Stress.Fixed.Observable) n
    simp only [zero_smul,abs_zero,zero_mul] at he
    exact he.trans_le hM
  push Not at h
  obtain ⟨Y,hy,hp⟩ := h
  exact ⟨Y,hy,fun hp' => (hp hp').elim⟩

theorem uniform (hν : IsFreeBoundaryState betaChi ν) (hC : 0 ≤ C)
    (hr : ∀ᶠ i in atTop, n i < N i) (h : Priced ν n N C) (hM : 0 ≤ M) (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ X : Reading, IsBoundedObservable X → DependsOn X (box (n i) : Set Site) →
      prediction X (n i) ≤ M → ∀ Y : Reading, Valid Y → DependsOn Y (box (N i) : Set Site)ᶜ →
      |∫ σ, X σ * Y σ ∂vacuum| ≤ C*M * Real.sqrt (∫ σ, Y σ ∂vacuum) + ε := by
  let P i (X : InnerReading (n i)) := ∀ Y : Reading, Valid Y → DependsOn Y (box (N i) : Set Site)ᶜ →
      |∫ σ, X.val σ * Y σ ∂vacuum| ≤ C*M * Real.sqrt (∫ σ, Y σ ∂vacuum) + ε
  choose X hX hP using fun i => witness hM (n i) (P i)
  have hB := mul_nonneg hC hM
  have hh := (h X M hM (.of_forall hX)).exterior hν hB hr 1 he
  have heq : ν.toMeasure = vacuum := congrArg ProbabilityMeasure.toMeasure
    (free_unique hν free_at_chi)
  simp only [heq] at hh
  filter_upwards [hh] with i hi Z hZ hz hb
  refine hP i ?_ ⟨Z,hZ,hz⟩ hb
  intro Y hy hs
  have ha : IsBoundedObservable Y := ⟨hy.1,1,hy.abs⟩
  refine (hi Y ha hy.abs hs).trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hB) _)
  simp only [sq]
  exact integral_mono ((ha.mul ha).integrable (freeState betaChi)) (hy.int vacuum)
    (fun σ => mul_le_of_le_one_right (hy.2 σ).1 (hy.2 σ).2)

end Outer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
