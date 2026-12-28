module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Area

/-! A new stress point only needs continuity away from the original
centers. The coefficient kills an open neighborhood of every collision. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell

open Packing (radius radius_le radius_pos Admits gap_le_one)
open Filter
open scoped Classical Topology ContDiff
open QFTInfra.Foundation QFTInfra.CFT
open Stress.WardFlux (specialField special_smooth)
open MeasureTheory

variable {S : Finset (Point 2)} {x y : Point 2} {A D t ρ : ℝ}
variable {s : Slots} {G : Slots → ℝ → ℝ}

theorem kernel_continuous (S : Finset (Point 2)) (ρ t : ℝ) (j : Entry) :
    Continuous (fun y => kernel S ρ t y j) := by
  have hv : Continuous (velocity ρ) := (continuous_const (y := ρ⁻¹)).smul
    (special_smooth 2).continuous
  have hb := (base_smooth (E := Point 2)).continuous_fderiv (by simp)
  have hc := (cutoff_smooth S).continuous_fderiv (by simp)
  exact ((continuous_apply j.1).comp hv).mul
    (((continuous_const.add (continuous_const.mul (hb.clm_apply hv))).mul
      (hc.clm_apply continuous_const)).sub
      ((continuous_const.mul (hc.clm_apply hv)).mul (hb.clm_apply continuous_const)))

def Regular (G : Slots → ℝ → ℝ) (s : Slots) (t : ℝ) : Prop :=
  ∀ j : Entry, ∀ y ∈ region (Point 2), y ∉ Packing.sites s →
    ContinuousAt (fun z => G ((z,j)::s) t) y

def integrand (G : Slots → ℝ → ℝ) (s : Slots) (ρ t : ℝ) (y : Point 2) :=
  ∑ j : Entry, kernel (Packing.sites s) ρ t y j * G ((y,j)::s) t

theorem integrand_zero (h : ¬ Admits fraction (Packing.sites s) y)
    (G : Slots → ℝ → ℝ) (ρ t : ℝ) : integrand G s ρ t y = 0 := by
  simp [integrand,kernel_zero h]

theorem integrand_outside (h : y ∉ region (Point 2))
    (G : Slots → ℝ → ℝ) (s : Slots) (ρ t : ℝ) : integrand G s ρ t y = 0 := by
  simp [integrand,kernel_outside h]

theorem Regular.continuous (h : Regular G s t) (ρ : ℝ) :
    ContinuousOn (integrand G s ρ t) (region (Point 2)) := by
  intro y hy
  apply ContinuousAt.continuousWithinAt
  by_cases hs : y ∈ Packing.sites s
  · refine (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds y (mul_pos fraction_pos (radius_pos (Packing.sites s) y))]
      with z hz
    exact integrand_zero (fun he => (Metric.mem_ball.mp hz).not_ge (he y hs)) G ρ t
  exact tendsto_finsetSum Finset.univ fun j _ =>
    ((kernel_continuous _ _ _ j).continuousAt.mul (h j y hy hs)).tendsto

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell
