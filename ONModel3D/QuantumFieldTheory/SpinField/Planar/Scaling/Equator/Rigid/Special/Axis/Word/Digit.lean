module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Reading.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Slab
import Mathlib.Tactic.Ring

/-! On a comparison table containing the observed digits, the finite
diagonal operator intertwines exactly with time-zero multiplication. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe

open Filter MeasureTheory StatisticalMechanics
open Equator.Loop.Time
open Equator.Plane (Bit word measurable_word)
open Equator.Plane.Bridge (Row hit)
open Recovery.Plane
open Recovery.Plane.Hole (Reading)
open Light.Plane (Whole atom atom_ae sampleAtom timeTranslate_zero)
open NonGaussian (betaChi)
open UniqueCFT.Entropy (readPattern)
open scoped InnerProductSpace Matrix.Norms.L2Operator

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν)

theorem measurable_value (b : Reading) : Measurable b.value := by
  have hp : Measurable (readPattern b.s) := Measurable.of_eval fun _ => measurable_pi_apply _
  exact (measurable_of_countable b.f).comp (hp.comp measurable_word)

theorem value_bound (b : Reading) (x : SpinConfiguration 2) : |b.value x| ≤ 1 := b.le_one _

def cut (b : Reading) : Whole ν →L[ℂ] Whole ν :=
  Sheet.slab hν 0 b.value (measurable_value b) (value_bound b)

theorem cut_norm (b : Reading) : ‖cut hν b‖ ≤ 1 :=
  Sheet.slab_norm hν 0 b.value (measurable_value b) (value_bound b)

theorem cut_entry (b : Reading) {s : Finset Bit} (h : b.s ⊆ s) (z : Row s) (y : Whole ν) :
    ⟪atom ν z,cut hν b y⟫_ℂ =
      (b.f (Light.Wave.restrictBits h z) : ℂ) * ⟪atom ν z,y⟫_ℂ := by
  rw [cut, Sheet.slab_inner, Nat.cast_zero,timeTranslate_zero]
  change ⟪(atom ν z).val,_⟫_ℂ = _ * ⟪(atom ν z).val,y.val⟫_ℂ
  rw [L2.inner_def,L2.inner_def,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [atom_ae ν z,Sheet.mul_ae ν.toMeasure b.value (measurable_value b)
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
    Reading.rowMultiplier b p (sampleAtom p z) =
      ((b p.1).f (Light.Wave.restrictBits h z) : ℂ) • sampleAtom p z := by
  ext x
  change (Reading.rowMultiplier b p (sampleAtom p z)).ofLp x =
    ((b p.1).f (Light.Wave.restrictBits h z) : ℂ) * (sampleAtom p z).ofLp x
  rw [Reading.rowMultiplier, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal,
    Reading.wave,dite_eq_left (h.trans hs),sampleAtom,dite_eq_left hs]
  change _ * (if Light.Wave.restrictBits hs x = z then Light.Wave.state.val p x else 0) =
    _ * (if Light.Wave.restrictBits hs x = z then Light.Wave.state.val p x else 0)
  by_cases hx : Light.Wave.restrictBits hs x = z
  · rw [← hx]
    rfl
  · rw [ite_eq_right hx,mul_zero,mul_zero]

open Light.Plane (selected selected_subset restrict align frame_apply frame_coeff direction)

theorem restrict_cut (b : ℕ → Reading) (p : Light.Index) (h : (b p.1).s ⊆ selected ν p)
    (y : Whole ν) :
    Reading.rowMultiplier b p (restrict ν p y) = restrict ν p (cut hν (b p.1) y) := by
  simp only [restrict,align,ContinuousLinearMap.comp_apply,frame_apply,map_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [frame_coeff,frame_coeff,map_smul]
  simp only [direction,inner_smul_left,cut_entry hν _ h,map_smul,
    sample_entry b p h (selected_subset ν p)]
  simp only [smul_smul]
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe
end
