module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Reduction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Lowering

/-! The real-color word space is invariant under radial contraction
and regularized lowering. Differentiating the state does not change
the sequence of internal labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg

open Critical Critical.Interaction Filter MeasureTheory Stress
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Insertion.Radial
open Stress.Fusion.Odd
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ t d : ℝ}

theorem real_state {a : Word} (ha : realWord a) (z : Config 2 a.length) :
    state (magneticExtension K) Δ a.label z ∈ realSpan K Δ := by
  rw [state]
  split
  · next h =>
    exact Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨⟨h.word a.label,ha⟩,rfl⟩)
  exact Submodule.zero_mem _

theorem real_map (L : Magnetic K Δ →L[ℝ] Magnetic K Δ)
    (h : ∀ a, realWord a → L (vector (magneticExtension K) Δ a) ∈ realSpan K Δ) :
    ∀ x ∈ realSpan K Δ, L x ∈ realSpan K Δ := by
  suffices hr : realSpan K Δ ≤ (realSpan K Δ).comap L.toLinearMap from fun _ hx => hr hx
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    ((Submodule.isClosed_topologicalClosure _).preimage L.continuous)
  rintro _ ⟨⟨a,ha⟩,rfl⟩
  exact h a ha

namespace Geometry

variable (h : Geometry K Δ)
include h

theorem stable : Stable (realSpan K Δ) := by
  refine ⟨Submodule.isClosed_topologicalClosure _,fun s hs => real_map _ ?_⟩
  intro a ha
  rw [flow_vector h.conformal h.bounded hs,orbit,scaled]
  exact Submodule.smul_mem _ _ (real_state ha _)

theorem derivative {a : Word} (ha : realWord a) (z : Config 2 a.length) :
    fderiv ℝ (state (magneticExtension K) Δ a.label) a.point z ∈ realSpan K Δ := by
  have hd := through (state_deriv h.conformal a.label a.good).differentiableAt z
  refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hd.tendsto_slope_zero_right ?_
  exact Eventually.of_forall fun _ => Submodule.smul_mem _ _
    (Submodule.sub_mem _ (real_state ha _) (real_state ha _))

theorem lower (ht : Regular t) (i : Fin 3) :
    ∀ x ∈ realSpan K Δ,
      lowered (magneticExtension K) Δ ht.radius i x ∈ realSpan K Δ := by
  refine real_map _ ?_
  intro a ha
  change lowered (magneticExtension K) Δ ht.radius i
    (lift (magneticExtension K) Δ (raw a)) ∈ realSpan K Δ
  rw [lowered_lift h.conformal h.bounded (transverse_bound h.conformal h.bounded) ht,
    shrink_raw,map_smul,K₀,lin_raw,Word.K,Stress.Insertion.Radial.K]
  have hw : realWord (ht.radius.word a) := ha
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ (h.derivative hw _)
    (Submodule.smul_mem _ _ (real_state hw _)))

theorem low_mem {x y : Magnetic K Δ} {i : Fin 3}
    (hx : x ∈ realSpan K Δ) (he : Eigen (magneticExtension K) Δ d x) (hy : Lowers i x y) :
    y ∈ realSpan K Δ := by
  obtain ⟨r,hr⟩ := exists_regular
  have hl : lowered (magneticExtension K) Δ hr.radius i x = r^d • y := by
    apply inner_lift_ext
    intro f
    rw [lowered_adjoint h.conformal h.bounded (transverse_bound h.conformal h.bounded) hr]
    change ⟪flow (magneticExtension K) Δ r x,_⟫_ℝ = _
    rw [he r hr.radius,real_inner_smul_left,real_inner_smul_left,hy f]
  have hmem := h.lower hr i x hx
  rw [hl] at hmem
  exact (Submodule.smul_mem_iff _ (Real.rpow_pos_of_pos hr.radius.1 _).ne').mp hmem

end Geometry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg
end
