module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Bound.Disk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! One strip ceiling and one pair bound valid at every width and throughout the thermal band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift

open MeasureTheory Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Equator.Window.Pulse

theorem Input.panel (hI : Input) (τ : Length.Band) :
    ∃ C d : ℝ, 0 ≤ C ∧ 0 < d ∧ ∀ᵐ ω ∂UniqueCFT.Entropy.Sweep.law, Tube.Box.Bound Equator.Plane.layer (Surface.record τ) ω C d := by
  obtain ⟨C,d,a⟩ := hI.panels
  exact ⟨C,d,a.nonneg,a.positive,a.bound τ⟩

namespace Bound

/-- The common buffer controls the strip rate even at widths below the buffer. -/
theorem pair_of_panels {C d : ℝ} (a : Panels C d) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ τ : Length.Band, ∀ t, pairLog (Surface.entropy τ) t ∈ Set.Icc 0 K := by
  have hC := a.nonneg
  have hd := a.positive
  have hs₀ := siteBound_nonneg
  let B := (C/d + 4*d*siteBound)/2
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨max (C/2) (d*B),by positivity,fun τ t => ?_⟩
  have hs := Surface.strip τ
  have h := Surface.partition τ
  have hb := h.buffered hC hd (a.bound τ)
  have hp := h.separated hd (a.bound τ)
  refine ⟨Tube.nonneg hs hb t,?_⟩
  rcases le_total d (2 * exp t) with hw|hw
  · apply le_max_of_le_left
    refine (mul_le_mul_of_nonneg_left (hs.gap_le hb hp (by positivity : 0 < 2*exp t) hw)
      (exp_pos _).le).trans_eq ?_
    field_simp
  apply le_max_of_le_right
  have hceil : stripCeiling (Surface.entropy τ) ≤ B := by
    apply csSup_le (Set.nonempty_Ioi.image _)
    rintro _ ⟨w,hw,rfl⟩
    exact hb.rate_bound hs.submod hs.translate hs.nonneg hs.site hs.empty hd le_rfl hw
  have hr := stripRate_nonneg hs.submod hs.translate hs.nonneg hs.site
    (mul_pos two_pos (exp_pos t)).le
  have hm : stripGap (Surface.entropy τ) (2 * exp t) ≤ B :=
    (sub_le_self _ hr).trans hceil
  exact (mul_le_mul_of_nonneg_left hm (exp_pos t).le).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hw,exp_pos t]) hB)

theorem pair (hI : Input) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ τ : Length.Band, ∀ t, pairLog (Surface.entropy τ) t ∈ Set.Icc 0 K := by
  obtain ⟨_,_,a⟩ := hI.panels
  exact pair_of_panels a

theorem pair_at (hI : Input) (τ : Length.Band) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t, pairLog (Surface.entropy τ) t ∈ Set.Icc 0 K := by
  obtain ⟨K,hK,h⟩ := pair hI
  exact ⟨K,hK,h τ⟩

end Bound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift
end
