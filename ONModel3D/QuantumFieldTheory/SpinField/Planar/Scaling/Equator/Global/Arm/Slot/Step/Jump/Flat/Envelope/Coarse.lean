module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Envelope.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Bootstrap.Future
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Wedge.Growth
import Mathlib.Tactic.Linarith

/-! Bound every historical force set before forming its supremum. A
single logarithmic estimate on this set and the half-disk majorant
gives the discounted bound on their sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Envelope

open MeasureTheory Set Filter Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Loop.Variation

variable {S : Finset Sweep.Site → ℝ} {b K r A : ℝ}

open Loop.Reverse.Bootstrap

theorem Rough.log_bound (hr : Rough S) :
    ∃ C ≥ (0:ℝ), ∀ r > (0:ℝ), ∀ x ∈ forceSet S r, x ≤ C * (1+Real.log (2+r)) := by
  obtain ⟨C,hC,hc⟩ := hr
  refine ⟨C,hC,fun r hpos x hx => ?_⟩
  rcases hx with rfl|⟨u,hu,H,hH,rfl⟩
  · exact mul_nonneg hC (add_nonneg zero_le_one (Real.log_nonneg (by linarith only [hpos])))
  have hl := Real.log_le_log (show 0 < 2+u by linarith only [hu.1])
    (add_le_add le_rfl hu.2)
  exact (hc u hu.1 H hH).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hl) hC)

theorem Rough.bounded (hr : Rough S) (hpos : 0 < r) : BddAbove (forceSet S r) := by
  obtain ⟨C,_,hc⟩ := hr.log_bound
  exact ⟨_,hc _ hpos⟩

theorem Rough.cost_nonneg (hr : Rough S) (hpos : 0 < r) : 0 ≤ cost S r :=
  le_csSup (hr.bounded hpos) (mem_insert _ _)

theorem Rough.cost_mono (hr : Rough S) : MonotoneOn (cost S) (Ioi 0) := by
  intro u _ v hv huv
  refine csSup_le ⟨0,mem_insert _ _⟩ ?_
  intro x hx
  apply le_csSup (hr.bounded hv)
  rcases hx with rfl|⟨w,hw,H,hH,rfl⟩
  · exact mem_insert _ _
  exact .inr ⟨w,⟨hw.1,hw.2.trans huv⟩,H,hH,rfl⟩

theorem overview (hs : StripEntropy S b) (he : ExteriorDecay S)
    (hk : 0 ≤ K) (hh : Step.HalfBound S K) (hr : Rough S) :
    FiniteWeight (total S) ∧ MonotoneOn (total S) (Ioi 0) ∧
    (∀ r > (0:ℝ), 0 ≤ total S r) ∧ (∀ r > (0:ℝ), Wedge.budget S r ≤ total S r) ∧
    ∀ r > (0:ℝ), ∀ H > (0:ℝ), r * (stripGap S r + Force.F S r H (r/4)) ≤ total S r := by
  have hp (x : ℝ) := Wedge.budget_nonneg hs he hk hh x
  refine ⟨?_,fun _ hu _ hv huv => add_le_add (Wedge.budget_mono hs he hk hh hu hv huv)
    (hr.cost_mono hu hv huv),fun _ hx => add_nonneg (hp _) (hr.cost_nonneg hx),
    fun _ hx => le_add_of_nonneg_right (hr.cost_nonneg hx),fun x hx H hH => ?_⟩
  · obtain ⟨C,hC,hc⟩ := hr.log_bound
    obtain ⟨L,hL,hl⟩ := Wedge.growth hs he hk hh
    refine FiniteWeight.of_log (add_nonneg hL hC) fun x hx => ?_
    rw [total,add_mul]
    exact add_le_add (hl x hx) (csSup_le ⟨0,mem_insert _ _⟩ (hc x hx))
  exact (le_csSup (hr.bounded hx) (.inr ⟨x,⟨hx,le_rfl⟩,H,hH,rfl⟩)).trans
    (le_add_of_nonneg_left (hp _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Envelope
end
