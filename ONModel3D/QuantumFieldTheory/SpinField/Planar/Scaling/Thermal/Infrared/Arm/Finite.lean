module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.End
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Four

/-! A single finite bound for both punctured-graph experiments. The
response is evaluated at the temperature of the failure probability. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction.WallGate.Angle (box_le_box)
open Stress.Fixed.Gap.Arm (Bad BondState)
open Rewire (annulus failure probability probability_nonneg)
open Classical

/-- A uniform fourth power bound on a finite annulus. -/
def FiniteBound (M : ℝ) (d : ℕ) : Prop :=
  ∀ β : ℝ, 0 ≤ β → β ≤ NonGaussian.betaChi →
    ∀ t r L : ℕ, 4*t ≤ r → d ≤ r → 128*(r+1) ≤ L →
    ∀ δ : ℝ, 0 ≤ δ → Response β (annulus r L) (annulus r L ∩ box (4*(r+1)))
      (annulus r L \ box (L/2-1)) δ → failure β t r L ≤ M * δ^4

theorem finite_bound (ht : Current.BoundedTwist) :
    ∃ M > (0 : ℝ), ∃ d : ℕ, FiniteBound M d := by
  obtain ⟨M,hM,d,hu⟩ := End.uniform ht
  refine ⟨M * 2^4, by positivity, d, fun β hβ hle t r L hr hd hL δ hδ hc => ?_⟩
  let Ω := box (4*L) \ box (4*t)
  let s := 2 * (r+1)
  have hs : 1 ≤ s := by unfold s; omega
  have hls : 64 * s ≤ L := by unfold s; omega
  have ha : annulus r L ⊆ Ω := by
    intro x hx
    obtain ⟨hx,hy⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨box_le_box (by omega : L ≤ 4*L) hx,
      fun hz => hy (box_le_box hr hz)⟩
  have hb : box L \ box (s-1) ⊆ annulus r L := by
    intro x hx
    obtain ⟨hx,hy⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨hx,fun hz => hy (box_le_box
      (by unfold s; omega : r ≤ s-1) hz)⟩
  rw [show 4*(r+1) = 2*s by unfold s; omega] at hc
  have hv := four_bound hs hls Finset.sdiff_subset hb ha hβ hle hδ hc
  have hm := hu β hβ hle r s L le_rfl (by unfold s; omega) (by omega) Ω ha
  have hp : failure β t r L ≤
      ∑ ω : BondState (annulus r L) with Bad s L ω, probability β (XY.freeLaw β Ω) ω := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun ω _ _ => probability_nonneg hβ _ _)
    intro ω hω
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, double_wall (Nat.succ_pos r)
      (by omega) (Finset.mem_filter.mp hω).2⟩
  exact (hp.trans hv).trans ((mul_le_mul_of_nonneg_right hm (by positivity)).trans_eq
    (by rw [mul_pow, mul_assoc]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm
end
