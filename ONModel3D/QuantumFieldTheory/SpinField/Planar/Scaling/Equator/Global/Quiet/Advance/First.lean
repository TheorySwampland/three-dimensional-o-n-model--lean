module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Advance.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Change.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.First
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Plane
import Mathlib.Tactic.Linarith

/-! Match the long pressure reading to the mean over the first aperture band. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet

open Filter Set Real MeasureTheory StatisticalMechanics
open scoped Topology
open UniqueCFT.Geometry (angleWidth angleWidth_pos)
open NonGaussian (betaChi)
open Plane (entropy)
open Loop Loop.Probe

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ × ℝ → ℝ} {T : ℝ}

theorem dyadic_first (hν : IsFreeBoundaryState betaChi ν)
    (hη : Weight η) (hn : 0 ≤ η) (hs : tsupport η ⊆ patch) (hT : 0 ≤ T)
    (t : ℕ → ℝ) (n : ℕ) :
    let ρ := distribution hη hn
    ∀ᶠ w in 𝓝[>] (0:ℝ), ∃ D : ℝ, ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ᶠ i in atTop,
      |middle (entropy ν) ρ T n t a i - (middle (entropy ν) ρ T n t 0 i +
        Change.caps (entropy ν) ρ T n (t i) w a)| ≤ D*a := by
  let ρ := distribution hη hn
  have hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1/2:ℝ) 2 :=
    (Chart.label hη hn hs).mono fun _ h => ⟨lt_trans (by norm_num) h.1,h.2⟩
  have hU : 0 < 3*angleWidth := by linarith only [angleWidth_pos]
  have hU' : 3*angleWidth ≤ π/2 := by unfold angleWidth; linarith only [pi_pos]
  filter_upwards [Ioo_mem_nhdsGT (half_pos pi_pos)] with w hw
  obtain ⟨A,C,hA,_,hc⟩ := plane_chord hν hη hn hs hT hU hw.1
  refine ⟨C,?_⟩
  filter_upwards [Ioc_mem_nhdsGT hA,Ioc_mem_nhdsGT (half_pos pi_pos)] with a ha ha'
  refine .of_forall fun i => ?_
  let δ := middle (entropy ν) ρ T n t a i - middle (entropy ν) ρ T n t 0 i
  have htest := readable (Plane.strip hν) hρ ha.1.le T (t i) n w (2*w)
  have hpoint (b : ℝ) (hb : b ∈ Icc w (2*w)) :
      |δ - test ρ T n (t i) (shoulders (entropy ν) b a)| ≤ C*a := by
    have hb' : b ∈ Ico w π := ⟨hb.1,by linarith only [hb.2,hw.2]⟩
    have h := first (Plane.strip hν) hρ ⟨ha'.1.le,ha'.2⟩ i
      (hc (3*angleWidth) ⟨le_rfl,hU'⟩ b hb' a ha (t i) n)
      (hc (π/2) ⟨hU',le_rfl⟩ b hb' a ha (t i) n)
    simpa only [δ,sub_sub] using h
  have h := dyadic_diff hw.1 (intervalIntegrable_const (c := δ)) htest hpoint
  rw [dyadic_const δ hw.1] at h
  simpa only [δ,Change.caps,sub_sub] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet
