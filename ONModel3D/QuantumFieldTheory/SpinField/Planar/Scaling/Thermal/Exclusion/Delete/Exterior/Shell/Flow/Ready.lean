module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow.Inverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow.Jacobian

/-! At large separation all times in the motion satisfy the same
regularity estimates. The resulting spatial map separates every
pair of distinct points in the shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow

open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.WardFlux
open Matrix Filter
open scoped Classical Topology ContDiff

variable {x y w : Point 2} {s t ρ : ℝ} {j : Fin 3}

structure Ready (ρ t : ℝ) : Prop where
  close : Small (t*ρ⁻¹)
  positive : ∀ x ∈ region (Point 2), 0 < weight ρ t x

theorem ready : ∀ᶠ ρ : ℝ in atTop, ∀ t ∈ Set.Icc (0:ℝ) 1, Ready ρ t := by
  have hs : ∀ᶠ u in 𝓝 (0:ℝ), ∀ t ∈ Set.Icc (0:ℝ) 1, Small (t*u) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have ht := (continuous_snd.mul continuous_fst).tendsto ((0:ℝ),t)
    change Tendsto (fun z : ℝ × ℝ => z.2*z.1) (𝓝 (0,t)) (𝓝 (t*0)) at ht
    rw [mul_zero] at ht
    exact ht.eventually small
  filter_upwards [tendsto_inv_atTop_zero.eventually hs,weight_eventually] with ρ hh hv t ht
  exact ⟨hh t ht,hv t ht⟩

theorem local_scale (hx : x ∈ region (Point 2)) (ρ t : ℝ) :
    divisor (t*ρ⁻¹) x = scale ρ t x := by
  rw [divisor,parameter_inside (by linarith only [hx.2]),scale,clock]

variable (h : Ready ρ t)
include h

theorem Ready.scale_bound (hx : x ∈ region (Point 2)) :
    1/2 < scale ρ t x ∧ scale ρ t x < 2 := by
  rw [← local_scale hx]
  exact ⟨(h.close x).1,(h.close x).2.1⟩

theorem Ready.scale_pos (hx : x ∈ region (Point 2)) : 0 < scale ρ t x :=
  lt_trans (by norm_num) (h.scale_bound hx).1

theorem Ready.separated (hx : x ∈ region (Point 2)) (hy : y ∈ region (Point 2)) :
    7/8 * dist x y ≤ dist (chart ρ t x) (chart ρ t y) ∧
      dist (chart ρ t x) (chart ρ t y) ≤ 9/8 * dist x y := by
  rw [← (agreement hx ρ t).self_of_nhds,← (agreement hy ρ t).self_of_nhds]
  exact h.close.distortion x y

theorem Ready.injective : Set.InjOn (chart ρ t) (region (Point 2)) := by
  intro x hx y hy he
  have hv := (h.separated hx hy).1
  rw [he,dist_self] at hv
  exact dist_eq_zero.mp (le_antisymm (by linarith only [hv]) dist_nonneg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow
