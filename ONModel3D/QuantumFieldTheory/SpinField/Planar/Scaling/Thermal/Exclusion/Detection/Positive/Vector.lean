module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Adjoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Rank

/-! The countable test table survives normalization. Both members of
the source pair use the same finite lattice operators and their true
adjoints on the enlarged plane space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical

open Selection.Threshold (Fiber)
open ContinuousLinearMap (adjoint)
open FixedCenter.Large.Projection (lift)
open scoped Topology

theorem Implements.scaled {I : Type} [Fintype I] {K : Kernel I}
    {T : Plane I →L[ℝ] Plane I} (h : Implements K T) {s : ℝ} (hs : 0 ≤ s) :
    Implements (K.scaled hs) (s • T) := by
  intro f
  rw [smul_apply,h,← map_smul]
  refine congrArg lift (ContinuousMap.ext fun x => ?_)
  exact (K.scaled_action hs f x).symm

private theorem dist_step {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {r : ℕ} (B : Extension (Square.Space r) H) (T : Square.Map r)
    (V : H →L[ℝ] H) (v : H) (s : ℝ) :
    dist (B.act (s • T) v) ((s • V) v) =
      ‖s‖ * dist (B.act T v) (V v) ∧
    dist (adjoint (B.act (s • T)) v) (adjoint (s • V) v) =
      ‖s‖ * dist (adjoint (B.act T) v) (adjoint V v) := by
  have he : B.act (s • T) = s • B.act T := B.linear.map_smul s T
  rw [he]
  simp only [map_smulₛₗ,starRingEnd_apply,star_trivial,smul_apply,
    dist_eq_norm,← smul_sub,norm_smul,and_self]

namespace AdjointDisk

variable {ι : Type*} {P : Fiber} {χ ψ : P.Charge} {l : Filter ι} {N : ι → ℕ}
  {A : AdjointDisk P χ ψ l N} {s : ℝ} {j : ℕ} {K : Board.Patch N (Axial.width j)}

set_option maxHeartbeats 400000 in
theorem Retains.strong (h : A.Retains s j K) :
    ∃ (b : Board l N (Axial.width j)) (E : P.E →L[ℝ] P.E)
      (U : ∀ i, Square.Map (size (Axial.width j) (N i))),
      b.Resolves b.signed A.x A.D ∧ b.Resolves (b.conjugate b.signed) A.y E ∧
      (∀ᶠ i in l, Implements (K i) (U i) ∧
        Implements ((Board.adj K) i) (adjoint (U i)) ∧ ‖U i‖ ≤ s) ∧
      ∀ k, Tendsto (fun i => dist ((b.B i).act (U i) (b.v k i))
        ((s • b.signed i) (b.v k i))) l (𝓝 0) ∧
      Tendsto (fun i => dist (adjoint ((b.B i).act (U i)) (b.v k i))
        (adjoint (s • b.signed i) (b.v k i))) l (𝓝 0) := by
  obtain ⟨b,E,J,T,hs,hx,hy,hK,hT,hv⟩ := h
  refine ⟨b,E,fun i => s • T i,hx,hy,?_,fun k => ?_⟩
  · filter_upwards [hT.kernel] with i hi
    have he : Implements (K i) (s • T i) := by
      rw [hK]
      exact hi.2.1.scaled hs
    refine ⟨he,he.transpose,?_⟩
    rw [norm_smul,Real.norm_of_nonneg hs]
    exact mul_le_of_le_one_right hs hi.2.2.1
  · have h₁ := (hv k).1.const_mul ‖s‖
    have h₂ := (hv k).2.const_mul ‖s‖
    rw [mul_zero] at h₁ h₂
    exact ⟨h₁.congr fun i => (dist_step (b.B i) (T i) (b.signed i) (b.v k i) s).1.symm,
      h₂.congr fun i => (dist_step (b.B i) (T i) (b.signed i) (b.v k i) s).2.symm⟩

end AdjointDisk
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive
end
