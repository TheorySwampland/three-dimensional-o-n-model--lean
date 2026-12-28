module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Flux.Taylor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Flux.Jet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Flux.Stokes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Flux.Affine

/-! Uniform bounds on the local rigid-motion data of the homogeneous
quadratic velocity and the cubic remainder. The constants depend on
the smooth velocity alone, and work at every root cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Flux

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open Matrix


variable {v : Point 2 → Point 2} {C r : ℝ}

theorem field_compact {w : Fin 3 → RealTest} (hw : ∀ i, HasCompactSupport ⇑(w i)) :
    HasCompactSupport (field w) := by
  have hc := isCompact_iUnion (fun i => (hw i).isCompact)
  refine hc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ hc.isClosed)
  intro x hx
  by_contra h
  apply hx
  funext i
  change w i x = 0
  exact image_eq_zero_of_notMem_tsupport (fun hi => h (Set.mem_iUnion.mpr ⟨i, hi⟩))

structure Regular (v : Point 2 → Point 2) (C : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ v
  pos : 0 < C
  second : ∀ o, ‖hessian v o‖ ≤ C
  change : ∀ o y, ‖hessian v y - hessian v o‖ ≤ C * ‖y - o‖

private theorem bounded_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point 2 → E} (hf : ContDiff ℝ ∞ f) (hh : HasCompactSupport f) :
    ∃ C : ℝ, 0 < C ∧ (∀ x, ‖f x‖ ≤ C) ∧ ∀ x y, ‖f y - f x‖ ≤ C * ‖y - x‖ := by
  obtain ⟨B, hb⟩ := hh.exists_bound_of_continuous hf.continuous
  obtain ⟨L, hl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hh hf (by simp)
  refine ⟨|B| + L + 1, by positivity, fun o => ?_, fun o y => ?_⟩
  · exact ((hb o).trans (le_abs_self _)).trans (by have := L.property; linarith)
  · rw [← dist_eq_norm, ← dist_eq_norm]
    exact (hl.dist_le_mul y o).trans
      (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg B]) dist_nonneg)

theorem regular (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) :
    ∃ C, Regular v C := by
  have hh : HasCompactSupport (hessian v) := (hc.fderiv ℝ).fderiv ℝ
  obtain ⟨C, hC, hb, hl⟩ := bounded_smooth (hessian_smooth hv) hh
  exact ⟨C, hv, hC, hb, hl⟩

theorem regular_stream (u : Test) : ∃ C, Regular (field (velocity u.stream)) C :=
  regular (field_smooth _) (field_compact (velocity_compact u.compact_stream))

theorem Regular.quadratic_bound (h : Regular v C) (o : Point 2) (hr : 0 ≤ r) :
    Mesh.Chain.LocalBound (rigid (quadratic v o)) (triangle (quadratic v o)) o r (24*C) 1 := by
  have hC := h.pos
  have hd (x : Point 2) (hx : ‖x - o‖ ≤ r) :
      ‖hessian v o (x - o)‖ ≤ C * r :=
    ((hessian v o).le_opNorm _).trans
      (mul_le_mul (h.second o) hx (norm_nonneg _) hC.le)
  refine localBound hr hC.le (fun x hx => ?_) (fun x hx => ?_)
  · let L := hessian v o (x-o)
    have he := (L.le_opNorm (x-o)).trans
      (mul_le_mul (hd x hx) hx (norm_nonneg _) (by positivity))
    rw [quadratic, norm_smul, Real.norm_eq_abs, pow_succ, pow_one, ← mul_assoc]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num : |(1/2 : ℝ)| ≤ 1)).trans he
  · rw [(quadratic_derivative h.smooth o x).fderiv, pow_one]
    exact hd x hx

theorem Regular.remainder_bound (h : Regular v C) (o : Point 2) (hr : 0 ≤ r) :
    Mesh.Chain.LocalBound (rigid (remainder v o)) (triangle (remainder v o)) o r (24*C) 2 :=
  localBound hr h.pos.le (fun _ hx => Flux.remainder_bound h.smooth h.pos.le (h.change o) hx)
    (fun _ hx => remainder_derivative_bound h.smooth h.pos.le (h.change o) hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Flux
end
