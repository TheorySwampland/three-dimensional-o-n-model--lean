module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Embedding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Digit
import Mathlib.Tactic.Ring

/-! One finite reading acts by multiplication in the infinite row
and on the corresponding finite digit space. The two actions agree
as soon as the alignment includes the observed bits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open Recovery.Plane.Hole (Reading)
open Equator.Rigid.Special.Axis.Probe (measurable_value value_bound)
open Recovery.Plane (face face_le)
open Recovery.Plane.Sheet (mul mul_ae mul_norm mul_adjoint)
open Ultra CenterPlane

open Equator.Plane (Bit data word place digit)
open Equator.Plane.Bridge (Row hit)
open Light.Plane (atom atom_ae)
open UniqueCFT.Entropy (readPattern)
open scoped Matrix.Norms.L2Operator

variable (β : Band)
local notation "μ" => ProbabilityMeasure.toMeasure (XY.freeState β)
local notation "E" => lpMeas ℂ ℂ face 2 μ

theorem reading_face (b : Reading) : Measurable[face] b.value := by
  apply measurable_observed (measurable_value b)
  intro σ τ h
  apply congrArg b.f
  funext j
  change digit j.val.2 (σ (place j.val.1)) = digit j.val.2 (τ (place j.val.1))
  rw [h _ (show place j.val.1 ∈ Stiffness.Markov.level 0 0 by simp [Stiffness.Markov.level,place])]

def cut (b : Reading) : Whole β →L[ℂ] Whole β :=
  (E).orthogonalProjectionOnto.comp
    ((mul μ b.value (measurable_value b) (value_bound b)).comp (E).subtypeL)

theorem cut_norm (b : Reading) : ‖cut β b‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul,cut,ContinuousLinearMap.comp_apply]
  refine (Submodule.norm_orthogonalProjectionOnto_apply_le _ _).trans ?_
  exact ((mul μ b.value (measurable_value b) (value_bound b)).le_of_opNorm_le
    (mul_norm _ _ _ _) x.val).trans_eq (one_mul _)

theorem cut_entry (b : Reading) {s : Finset Bit} (h : b.s ⊆ s) (z : Row s) (y : Whole β) :
    ⟪atom (XY.freeState β) z,cut β b y⟫_ℂ =
      (b.f (Light.Wave.restrictBits h z) : ℂ) * ⟪atom (XY.freeState β) z,y⟫_ℂ := by
  rw [cut,ContinuousLinearMap.comp_apply,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  change ⟪(atom (XY.freeState β) z).val,mul μ b.value (measurable_value b) (value_bound b) y.val⟫_ℂ =
    _ * ⟪(atom (XY.freeState β) z).val,y.val⟫_ℂ
  rw [L2.inner_def,L2.inner_def,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [atom_ae (XY.freeState β) z,mul_ae μ b.value (measurable_value b)
    (value_bound b) y.val] with σ hz hy
  rw [hz,hy]
  by_cases hs : σ ∈ hit z
  · have he : readPattern s (word σ) = z := hs
    have hval : b.value σ = b.f (Light.Wave.restrictBits h z) := by
      rw [← he]
      rfl
    rw [hval,RCLike.inner_apply,RCLike.inner_apply,mul_assoc]
  · rw [Set.indicator_of_notMem hs,inner_zero_left,inner_zero_left,mul_zero]

theorem sample_entry (b : ℕ → Reading) (p : Light.Index)
    {s : Finset Bit} (h : (b p.1).s ⊆ s) (hs : s ⊆ Light.Patch.total p) (z : Row s) :
    Reading.rowMultiplier b p (sampleAtom β p z) =
      ((b p.1).f (Light.Wave.restrictBits h z) : ℂ) • sampleAtom β p z := by
  ext x
  change (Reading.rowMultiplier b p (sampleAtom β p z)).ofLp x =
    ((b p.1).f (Light.Wave.restrictBits h z) : ℂ) * (sampleAtom β p z).ofLp x
  rw [Reading.rowMultiplier, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal,
    Reading.wave,dite_eq_left (h.trans hs),sampleAtom,dite_eq_left hs]
  change _ * (if Light.Wave.restrictBits hs x = z then Light.Wave.full (data (sample β p.2.1)) (Light.Patch.total p) x else 0) =
    _ * (if Light.Wave.restrictBits hs x = z then Light.Wave.full (data (sample β p.2.1)) (Light.Patch.total p) x else 0)
  by_cases hx : Light.Wave.restrictBits hs x = z
  · rw [← hx]
    rfl
  · rw [ite_eq_right hx,mul_zero,mul_zero]

open Light.Plane (align frame_apply frame_coeff direction)

theorem restrict_cut (b : ℕ → Reading) (p : Light.Index) (h : (b p.1).s ⊆ selected β p)
    (y : Whole β) :
    Reading.rowMultiplier b p (restrict β p y) = restrict β p (cut β (b p.1) y) := by
  simp only [restrict,align,ContinuousLinearMap.comp_apply,frame_apply,map_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [frame_coeff,frame_coeff,map_smul]
  simp only [direction,inner_smul_left,cut_entry β _ h,map_smul,
    sample_entry β b p h (selected_subset β p)]
  simp only [smul_smul]
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane
end
