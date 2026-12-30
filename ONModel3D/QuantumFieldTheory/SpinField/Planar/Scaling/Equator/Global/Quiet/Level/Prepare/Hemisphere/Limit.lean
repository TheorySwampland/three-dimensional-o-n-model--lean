module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Hemisphere.Window
import Mathlib.Tactic.Linarith

/-! The mean square limit of the planar readings exists and is common
to all interior angles. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Filter MeasureTheory Set Real
open Critical.Rotation (Plane)
open Rigid.Special.Axis.Reading (event)
open scoped Topology ENNReal

variable {c Δ A : ℝ} {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)

include hu

theorem RayReading.norm_le {ψ : Plane → ℝ} {Z : Lp ℝ 2 Q.toMeasure}
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (h : RayReading hm c ψ Z) (hA : 0 ≤ A)
    (h₀ : ∀ p, 0 ≤ ψ p) (hψ : ∀ p, ψ p ≤ A * base (3-Δ) p) :
    ‖Z‖ ≤ A * √(size Δ) := by
  obtain ⟨X,hX,_⟩ := id h
  refine le_of_tendsto (h.limit hu hX.smooth hX.compact).norm (.of_forall fun m => ?_)
  refine le_of_sq_le_sq ?_ (mul_nonneg hA (sqrt_nonneg _))
  rw [reading_sq,mul_pow,sq_sqrt (size_nonneg _)]
  refine energy_le_size hΔ (SchwartzMap.continuous _).measurable hA fun p => ?_
  rw [RayReading.slab_lintegral,Real.eNorm_of_nonneg (h₀ p)]
  exact ENNReal.ofReal_le_ofReal (hψ p)

namespace Hemisphere

variable (hΔ : Δ ∈ Ioo (0:ℝ) 1) {Y : ℕ → ℝ → Lp ℝ 2 Q.toMeasure}
    (hY : ∀ n θ, RayReading hm c (leaf n (Sphere.test (3-Δ) n) θ) (Y n θ))

include hΔ hY

theorem dist_zero {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    {i j : ι → ℕ} (hi : Tendsto i l atTop) (hj : Tendsto j l atTop)
    {a b : ℝ} (ha : a ∈ Ioo 0 π) (hb : b ∈ Ioo 0 π) :
    Tendsto (fun n => dist (Y (i n) a) (Y (j n) b)) l (𝓝 0) := by
  refine RayReading.dist_tendsto hu hΔ (A := 1+1) (fun n => hY (i n) a)
    (fun n => hY (j n) b) ?_ ?_
  · intro n p
    rw [add_mul]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (leaf_nonneg (Sphere.valid _ _).2 _ _ _)]
      exact leaf_le (Sphere.valid _ _).2 (bound _ _) _ _ _
    · rw [abs_of_nonneg (leaf_nonneg (Sphere.valid _ _).2 _ _ _)]
      exact leaf_le (Sphere.valid _ _).2 (bound _ _) _ _ _
  · intro p
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hi.eventually (leaf_eventually (3-Δ) ha p),
      hj.eventually (leaf_eventually (3-Δ) hb p)] with n h₁ h₂
    rw [h₁,h₂,sub_self]

theorem common :
    ∃ X : Lp ℝ 2 Q.toMeasure, ∀ θ ∈ Ioo 0 π, Tendsto (fun n => Y n θ) atTop (𝓝 X) := by
  have hm : π/2 ∈ Ioo (0:ℝ) π := ⟨pi_div_two_pos,half_lt_self pi_pos⟩
  have hc : CauchySeq fun n => Y n (π/2) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0,← prod_atTop_atTop_eq]
    exact dist_zero hu hΔ hY tendsto_fst tendsto_snd hm hm
  obtain ⟨X,hX⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨X,fun θ hθ => tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have ht := (dist_zero hu hΔ hY tendsto_id tendsto_id hθ hm).add
    (tendsto_iff_dist_tendsto_zero.mp hX)
  rw [zero_add] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => dist_nonneg) fun n => dist_triangle _ (Y n (π/2)) _

end Hemisphere
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
