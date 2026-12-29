module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Box
import Mathlib.Tactic.Linarith

/-! # A frame in the unit cell with controlled finite charge -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light

open Filter Set MeasureTheory StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open NonGaussian (betaChi)
open Arm.Opening

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {A C X : Set ℂ} {K ε : ℝ}

theorem witness (hν : IsFreeBoundaryState betaChi ν)
    (ha : Sweep.Window A) (hc : Sweep.Window C) (hx : Sweep.Window X)
    (he : 0 < ε) (h : Arm.Buffer.price (Plane.entropy ν) A C X ≤ K) :
    ∃ ω : Circle × ℂ, ω.2 ∈ Sweep.cell ∧ ∀ᶠ n : ℕ in atTop,
      Finite.fee (Plane.record n ∅) (sites ω A) (sites ω C) (sites ω X) ≤ K+ε := by
  obtain ⟨hi,hm⟩ := Arm.Opening.mean (Plane.entropy ν) ha hc hx
  have hu : ∃ ω : Circle × ℂ, ω.2 ∈ Sweep.cell ∧
      reading (Plane.entropy ν) A C X ω < K+ε := by
    by_contra! hn
    have hb := integral_mono_ae (integrable_const (μ := Sweep.law) (K+ε)) hi
      (ae_mem_cell.mono fun ω hω => hn ω hω)
    rw [integral_const,probReal_univ,one_smul,hm] at hb
    linarith only [hb,h,he]
  obtain ⟨ω,hω,hk⟩ := hu
  refine ⟨ω,hω,?_⟩
  exact ((Finite.tendsto (Plane.box hν) (sites ω A) (sites ω C) (sites ω X)).eventually_lt_const hk).mono fun _ hn => hn.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light
end
