module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Near.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Near.Splits
import Mathlib.Tactic.Linarith

/-! Panels of polynomial precision at every local radius. A single
wall suffices if the radius is too small for the dyadic construction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Far

open Filter MeasureTheory Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (boxSum twoPoint)
open NonGaussian.Bridge (freeGraph response)
open NonGaussian.Bridge.Prediction (observedSites mem_observedSites through_add_real)
open Equator.Window Equator.Window.Bridge
open Equator.Window.Ramp (Panel Label truth sites)
open Equator.Prior.Sheet (Thin window window_core cube_mono)
open Detect (Row Coupling coupling_pos)
open Critical (pointDecayConstant pointDecayConstant_pos)

variable {β C D E γ N M H Q : ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)}
    {r n m : ℕ} {c d : Site} {Λ S U V : Finset Site} {L R : Panel}

open Critical
open LayerBridge.Surface (InRegion)
open Equator.Window.Ramp (Ready Rate ball Gap)
open Equator.Window.Ramp.Shell (Auxiliary.error)
open Detect.Window.Ramp.Shell (Origin)
open Stress.Fixed.Construction.Displacement.Report

private theorem direct (o : Origin) (hμ : Row β μ) (hR : 1 ≤ r)
    (hΛ : move c (box (20*r)) ⊆ Λ) (σ : SpinConfiguration 2) (hj : S ⊆ window c r)
    (hN : o.d.H ≤ N) (hl : (r:ℝ) ≤ N ^ (4 * o.d.p)) [Coupling β] :
    ∃ Y : Panel, Y.Fits (full c r).band (N^(32*o.d.p)) ∧
      Auxiliary.error (volumeLaw β Λ 0 σ) (boxSum μ r) (window c r)
        (truth S) (full c r) Y ≤ o.d.limit N := by
  let g := full c r
  let X := boxSum μ r
  have hx : 0 < X := hμ.boxSum_pos r
  have hμ' := window_region β hR hΛ σ
  have hn : 1 ≤ N := by linarith [o.d.two]
  have hd' : 0 < o.d.C := by linarith [o.d.constant]
  have hp : 0 < N := by linarith
  have hr : 1 ≤ (r:ℝ) := by exact_mod_cast hR
  have hw : 1 ≤ g.width * r := by rw [full_width,one_mul]; exact hr
  have hf := (g.face_count hr).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl 2) (by norm_num))
  have hY : Real.sqrt X ≤ 6 * N ^ (6 * o.d.p) := Ramp.mass μ hr hn hl
  have hu : neighborhood (ball c r 2) ⊆ window c r := by
    rw [ball_two]
    exact (Ramp.neighbor_ball c (2*r)).trans (cube_mono (by omega))
  have hd : sites (truth S) ⊆ window c r := by rw [Ramp.sites_truth]; exact hj
  have h : Ready o.d ⌈N^o.d.p⌉₊ 1 N := ⟨hN,Nat.le_ceil _,by simpa using hn⟩
  refine ⟨g.screen (N^(16*o.d.p)),⟨g.face_subset hw,fun i _ => ⟨sq_nonneg _,?_⟩⟩,?_⟩
  · change (N ^ (16 * o.d.p)) ^ 2 ≤ _
    rw [← pow_mul,show 16 * o.d.p * 2 = 32 * o.d.p by omega]
  apply (Detect.Window.Ramp.Shell.wall g hμ' X hu sdiff_subset hd hw _).trans
  calc
    _ ≤ ∑ _ ∈ g.face, o.d.C * Real.sqrt X / N ^ (16 * o.d.p) := by
      apply sum_le_sum
      intro i hi
      have hi' : {i} ⊆ ball c r 2 := (singleton_subset_iff.mpr hi).trans
        ((g.face_subset hw).trans (sdiff_subset.trans (Ramp.ball_mono g.two)))
      exact Detect.Window.Ramp.Shell.point_bound hμ' hx ((Layer.Ramp.neighbors hi').trans hu)
        (by positivity) (base o β)
    _ = (g.face.card : ℝ) * (o.d.C * Real.sqrt X / N ^ (16 * o.d.p)) := by
      rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul hf (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hY hd'.le) (by positivity))
      (by positivity) (by positivity)).trans h.last

theorem screens (htw : Current.BoundedTwist) (o : Origin) (hQ : 0 ≤ Q) :
    ∀ᶠ x : ℝ in atTop, ∀ (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2)) [Coupling β],
    Row β μ → ∀ {r : ℕ} {c : Site} {Λ S : Finset Site} (σ : SpinConfiguration 2),
    1 ≤ r → ((r:ℝ) * Thermal.m β ≤ 1 ∨ r = 1) → move c (box (20*r)) ⊆ Λ →
    S ⊆ window c r → Thin S Q →
    ∃ Y : Panel, Y.Fits (move c (box (2*r))) ((2*x)^(32*o.d.p)) ∧
      Auxiliary.error (volumeLaw β Λ 0 σ) (boxSum μ r) (window c r)
        (truth S) (full c r) Y ≤ o.d.limit x := by
  obtain ⟨Z,hZ⟩ := available htw o Q hQ
  filter_upwards [eventually_ge_atTop Z,eventually_ge_atTop o.d.H] with x hz hx
  intro β μ _ hμ r c Λ S σ hr hmass hΛ hj hS
  have h₁ : 1 ≤ x := by linarith [o.d.two]
  have h₂ : 2 ≤ 2*x := by linarith
  have hh := window_region β hr hΛ σ
  have hu : neighborhood (ball c r 2) ⊆ window c r := by
    rw [ball_two]
    exact (Ramp.neighbor_ball c (2*r)).trans (cube_mono (by omega))
  have hd : sites (truth S) ⊆ window c r := by rw [Ramp.sites_truth]; exact hj
  have hfit : (full c r).band ⊆ move c (box (2*r)) := by rw [full_band]; exact sdiff_subset
  by_cases hl : (r:ℝ) ≤ (2*x)^(4*o.d.p)
  · obtain ⟨Y,hy,he⟩ := direct o hμ hr hΛ σ hj (by linarith) hl
    refine ⟨Y,⟨hy.1.trans hfit,hy.2⟩,he.trans ?_⟩
    exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow (by positivity) (by linarith) o.d.pos.le)
  have hm : (r:ℝ) * Thermal.m β ≤ 1 := hmass.resolve_right fun he => hl (by
    rw [he,Nat.cast_one]; exact one_le_pow₀ (by linarith))
  have hs := hZ β μ hμ σ hm hr hΛ hj hS
  obtain ⟨⟨Y,hy,-,he⟩,_⟩ := Detect.Window.Ramp.Shell.Auxiliary.Splits.start hs.splits
    (μ := μ) hh hu hd (base o β) (hμ.boxSum_pos r) hr le_rfl le_rfl
    (full c r) sdiff_subset hx hz (by rw [full_width]; simpa using h₁) (le_of_not_ge hl)
  exact ⟨Y,⟨hy.1.trans hfit,hy.2⟩,he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Far
end
