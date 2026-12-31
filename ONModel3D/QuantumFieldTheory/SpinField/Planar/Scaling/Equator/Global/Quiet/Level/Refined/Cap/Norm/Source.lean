module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Generate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Polar.Relative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Spherical
import Mathlib.Tactic.Linarith

/-! The positive measured source is in the closed span used in
the disk estimate. This requires no invariance of the extra
sectors and no identification of the full magnetic net. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Norm

open Critical Filter MeasureTheory Real Set
open Planar.Recovery.Plane (future space)
open QFTInfra.Foundation (Point)
open Cap.Scalar (Test generated generators)
open scoped Topology

variable {Q : FieldLaw 2} {c Δ A : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (j : space Q →ₗᵢ[ℂ] H) (d : Scalar.Law Q c Δ) {F : Point 2 → ℝ}
    {X : Lp ℝ 2 Q.toMeasure}

theorem source (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (h : Upper (3-Δ) A F)
    (hr : DensityReads d.unit (future.indicator F) X)
    (hx : MemLp (fun w => exp (X w)) 2 Q.toMeasure) :
    j (fieldSource hx) ∈ generated (generators j c) := by
  let Y (n : ℕ) := reading d.unit (h.cut n)
  have ht : Tendsto Y atTop (𝓝 X) := hr.limit hΔ h.exhaust
  obtain ⟨B,hB⟩ := ht.norm.bddAbove_range
  let σ := max 1 B
  have hσ : 0 < σ := zero_lt_one.trans_le (le_max_left _ _)
  have hy (n : ℕ) : Tame Q.toMeasure rate σ (Y n) :=
    Level.Even.tame_reading d.unit d.regular hσ (h.exhaust.window n)
      ((show ‖Y n‖ ≤ B from hB ⟨n,rfl⟩).trans (le_max_right _ _))
  have hz := Level.Even.tame_limit hy ht
  have he := Level.Polar.expVector_tendsto hσ hy hz ht j
  rw [fieldSource,map_smul]
  refine Submodule.smul_mem _ _ (mem_closure_of_tendsto he (.of_forall fun n => ?_))
  have hw := h.exhaust.window n
  let a : Test Q c := ⟨h.cut n,hw.1,hw.2,fun _ ht => h.cut_support n ht,d.mem hw⟩
  refine Submodule.subset_span ⟨a,congrArg j ?_⟩
  exact expVector_congr a.finite _ (reading_ae d.unit _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Norm
