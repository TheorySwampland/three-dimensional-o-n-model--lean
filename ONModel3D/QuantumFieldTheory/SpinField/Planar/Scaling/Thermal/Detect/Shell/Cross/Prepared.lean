module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Shell.Regularize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross.Prepared
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Shell.Cross.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Reduction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Ratio

/-! Control of the cross by one small prediction and separate arm tests, at
every coupling below the critical one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Cross

open Stress Stress.Fixed Stress.Fixed.Shell Stress.Fixed.Shell.Cross
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical NonGaussian Construction Construction.WallGate Filter MeasureTheory
open scoped Topology

variable {β : ℝ}

open Slide (Arm coord)

open XY.Current (internalBonds mem_internal internal_mono)

variable {n w v m : ℕ} {X H : Observable} {ε c : ℝ}

/-- The signed insertion once the first box has been resampled. -/
def prepared (β : ℝ) (n : ℕ) (X : Observable) :=
  gibbsAverage β (box (scale n - 1)) X

theorem prepared_mass (n : ℕ) (hf : Continuous X) :
    (∫ σ, |prepared β n X σ| ∂(freeCube β (scale n)).toMeasure) = prediction β X (scale n) :=
  (prediction_wall hf.measurable _).symm

theorem wall_test (hn : 0 < n) (hf : Continuous X)
    (hx : DependsOn X (box (n-1) : Set Site))
    (ht : ∀ H : Observable, Continuous H → DependsOn H (cubeWall n : Set Site) →
      (∀ σ, |H σ| ≤ 1) → (∫ σ, X σ * H σ ∂(freeCube β n).toMeasure) ≤ ε) :
    prediction β X n ≤ ε := by
  let P := gibbsAverage β (box (n-1)) X
  have hp : Continuous P := continuous_gibbsAverage (.of_continuous hf) hx
  have hs : DependsOn P (cubeWall n : Set Site) :=
    wall_dependsOn hn hf.measurable (hx.mono (Finset.coe_subset.mpr
      (Critical.Cut.box_subset (Nat.sub_le n 1))))
  rw [prediction_wall hf.measurable]
  refine le_of_forall_pos_le_add fun t ht' => ?_
  let H := fun σ => Fence.sign t (P σ)
  have hh : Continuous H := (Fence.sign_cont ht').comp hp
  have hu : DependsOn H (cubeWall n : Set Site) :=
    fun ⦃_ _⦄ he => congrArg (Fence.sign t) (hs he)
  have h := ht H hh hu (fun _ => Fence.sign_bound ht' _)
  rw [freeCube, ← Joint.resample_free (freeCube_interior hn (Nat.sub_le n 1))
    hf hh hu Finset.sdiff_disjoint] at h
  have hi := Fence.integral_sign ((IsBoundedObservable.of_continuous hp).integrable
      (freeCube β n)) ht'
  simp_rw [mul_comm (Fence.sign t _)] at hi
  exact hi.trans (add_le_add_left h t)

namespace Frame

variable (h : Frame n w)

include h

theorem prepared_local (hf : Continuous X)
    (hx : DependsOn X (box (scale n - 1) : Set Site)) :
    Continuous (prepared β n X) ∧ DependsOn (prepared β n X) (box (scale n) : Set Site) := by
  have hl : 0 < scale n := by have := h.base; omega
  have hp := wall_dependsOn (β := β) hl hf.measurable (hx.mono (Finset.coe_subset.mpr
    (Critical.Cut.box_subset (Nat.sub_le (scale n) 1))))
  exact ⟨continuous_gibbsAverage (.of_continuous hf) hx,
    hp.mono (Finset.coe_subset.mpr Finset.sdiff_subset)⟩

theorem square_prepared [Coupling β] {A d : ℝ} (hc : Costs β n (w-2) A) (hd : 0 ≤ d)
    (hf : Continuous X) (hx : DependsOn X (box (scale n - 1) : Set Site))
    (hh : Continuous H) (hu : DependsOn H (unionOf (output (n/2) w) : Set Site))
    (hb : ∀ σ, |H σ| ≤ 1)
    (ht : Joint.Products β (volume (n/2) w) (output (n/2) w) (prepared β n X) d) :
    (∫ σ, prepared β n X σ * H σ
      ∂(volumeLaw β (volume (n/2) w) 0 (exterior 0)).toMeasure)^2 ≤
        d * A^19 * prediction β X (scale n) := by
  have hw := h.wide
  have hs := h.inner
  have hn := h.half
  have hl := h.center
  have L := layout hc (u := n / 2) (s := scale n) (w := w) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have ho : (0 : Site) ∈ volume (n / 2) w :=
    h.core_subset (mem_box_norm.mpr (by simp))
  obtain ⟨hP, hr⟩ := prepared_local h hf hx
  refine (L.square (coupling_pos β).le ⟨0, ho⟩
    (open_passage (by omega) _) hd hP hr hh hu hb ht).trans_eq ?_
  change d * (A^2) ^ Fintype.card Arm *
    (A ^ Fintype.card (Option Arm) *
      (∫ σ, |prepared β n X σ| ∂(freeCube β (scale n)).toMeasure)) = _
  rw [prepared_mass _ hf, Fintype.card_option, show Fintype.card Arm = 6 by decide]
  ring

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Cross
end
