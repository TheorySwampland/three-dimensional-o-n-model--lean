module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Flux.Weight
import Mathlib.Tactic.Linarith

/-! Both losses are exactly zero near the magnetic leg.
This uses flatness on the two neighbors of a root as well
as at the root itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh
open Selection.Observation.Estimate.Discrete (Raw vector tensor diff)
open Selection.Observation.Estimate.Discrete.Common
open Displacement (step)
open Response (mesh mesh_val)
open Selection.Speed (spacing)
open QFTInfra.LatticeMaximalCorrelation (shift)
open OrderedPhase.Wick (axisDerivative)
open Insertion (Frame)
open Rigid.Special.WallFilter
open Real (exp)

variable {F : Frame} {n : ℕ} {i : Fin 3} {u K : ℝ} {U : Raw}

open Response.Flux (field)
open Filter
open scoped Topology
variable {a : Site}

theorem Aligned.extent (h : Aligned F u n) : 3*n ≤ F.extent u := by
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  exact (show 3*(n:ℝ) ≤ 8*(u*exp F.t) by linarith only [h.lower,h.large]).trans
    (Nat.le_ceil _)

theorem Aligned.gap (h : Aligned F u n)
    (ha : a ∉ Count.annulus (Count.inner (exp F.t) u)) :
    ‖a‖ ≤ u*exp F.t/3 ∨ 8*(u*exp F.t) ≤ ‖a‖ := by
  obtain ⟨_,hl,hh⟩ := Count.inner_bounds h.large
  by_cases he : a ∈ box (2048*Count.inner (exp F.t) u)
  · have ht := le_of_not_gt fun ht => ha (Count.mem_annulus.mpr ⟨he,ht⟩)
    left
    linarith only [ht,hl,h.large]
  have ht := lt_of_not_ge (mt mem_box_norm.mpr he)
  push_cast at ht
  right
  linarith only [ht,hh,h.large]

theorem sample_near (s : Stream i) (h : Aligned F u n) (ha : ‖a‖ ≤ u*exp F.t/3)
    (e : Site) (he : ‖e‖ ≤ 1) (j : Fin 3) :
    sampleValue s n j (a+e) = (Pi.single i 1 : Point 2) j := by
  apply congrFun (s.steady _ _) j
  rw [band_norm h.index,div_lt_one (Nat.cast_pos.mpr h.index)]
  linarith only [h.large,h.upper,ha,he,norm_add_le a e]

theorem sample_outside (s : Stream i) (h : Aligned F u n) (ha : 8*(u*exp F.t) ≤ ‖a‖)
    (e : Site) (he : ‖e‖ ≤ 1) (j : Fin 3) :
    sampleValue s n j (a+e) = 0 := by
  have hv : 2 < ‖Stress.position (mesh n) (a+e)‖ := by
    have hr := norm_sub_le (a+e) e
    rw [add_sub_cancel_right] at hr
    rw [band_norm h.index,lt_div_iff₀ (Nat.cast_pos.mpr h.index)]
    linarith only [h.large,h.lower,ha,he,hr]
  exact congrFun (s.supported.velocity hv) j

theorem change_support (h : Aligned F u n) (s : Stream i) (j : Fin 3)
    (ha : a ∉ Count.annulus (Count.inner (exp F.t) u)) :
    change F u s n j a = 0 := by
  have hc := F.clip_cut h.pos
  rcases h.gap ha with he|he
  · have hv := sample_near s h he 0 (by simp) j
    rw [add_zero] at hv
    rw [change,volumeValue,hv,hc.core a (by linarith only [he,h.large]),volumeWeight,sub_self]
  have hv := sample_outside s h he 0 (by simp) j
  rw [add_zero] at hv
  rw [change,volumeValue,hv,hc.exterior a he,mul_zero,zero_mul,sub_zero]

theorem smooth_zero (s : Stream i) (hn : 0 < n) (ha : a ∉ box (3*n))
    (F : Frame) (l j : Fin 3) : smoothValue F s n l j a = 0 := by
  have he := lt_of_not_ge (mt mem_box_norm.mpr ha)
  push_cast at he
  have h₁ : 2 < ‖Stress.position (mesh n) a‖ := by
    rw [band_norm hn,lt_div_iff₀ (Nat.cast_pos.mpr hn)]
    linarith
  have h₂ : ⇑(Stokes.velocity s.P j) =ᶠ[𝓝 (Stress.position (mesh n) a)] fun _ => (0:ℝ) :=
    (s.outside h₁).mono fun _ hy => congrFun hy j
  have hz : axisDerivative l (Stokes.velocity s.P j) (Stress.position (mesh n) a) = 0 := by
    change fderiv ℝ _ _ (Pi.single l 1) = _
    rw [h₂.fderiv_eq,fderiv_const_apply,zero_apply]
  rw [smoothValue,hz,mul_zero,mul_zero]

theorem volume_zero (s : Stream i) (hn : 0 < n) (ha : a ∉ box (3*n))
    (F : Frame) (j : Fin 3) : volumeValue F s n j a = 0 := by
  have he := lt_of_not_ge (mt mem_box_norm.mpr ha)
  push_cast at he
  have h₁ : 2 < ‖Stress.position (mesh n) a‖ := by
    rw [band_norm hn,lt_div_iff₀ (Nat.cast_pos.mpr hn)]
    linarith
  have hz : sampleValue s n j a = 0 := congrFun (s.supported.velocity h₁) j
  rw [volumeValue,hz,mul_zero]

theorem discrepancy_support (h : Aligned F u n) (s : Stream i) (l j : Fin 3)
    (ha : a ∉ Count.annulus (Count.inner (exp F.t) u)) :
    discrepancy F s n l j a = 0 := by
  have hi : ‖step l‖ ≤ 1 := by simpa using mem_box_norm.mp (Displacement.step_mem l)
  have hi' : ‖-step l‖ ≤ 1 := by simpa only [norm_neg] using hi
  rw [discrepancy,diff_eq,diff,sub_eq_add_neg a]
  rcases h.gap ha with he|he
  · have h₁ : ‖Stress.position (mesh n) a‖ < 1 := by
      rw [band_norm h.index,div_lt_one (Nat.cast_pos.mpr h.index)]
      linarith only [he,h.large,h.upper]
    have h₂ : ⇑(Stokes.velocity s.P j) =ᶠ[𝓝 (Stress.position (mesh n) a)]
        fun _ => (Pi.single i 1 : Point 2) j :=
      (s.near h₁).mono fun _ hy => congrFun hy j
    have hz : axisDerivative l (Stokes.velocity s.P j) (Stress.position (mesh n) a) = 0 := by
      change fderiv ℝ _ _ (Pi.single l 1) = _
      rw [h₂.fderiv_eq,fderiv_const_apply,zero_apply]
    rw [smoothValue,hz,sample_near s h he _ hi,sample_near s h he _ hi']
    simp
  have hz : a ∉ box (3*n) := by
    intro ht
    have hv := mem_box_norm.mp ht
    push_cast at hv
    linarith only [he,hv,h.lower,h.large]
  rw [smooth_zero s h.index hz,sample_outside s h he _ hi,sample_outside s h he _ hi']
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
