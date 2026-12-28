module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Tilt.Chart
public import UniqueCFT.Entropy.SweepMean

/-! # Trading the orientation average for a pair of opposite tests -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening

open Filter MeasureTheory Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open Window.Pulse.Tube (Box)
open Slot Buffer

variable {S : Finset Sweep.Site → ℝ} {Λ : ℕ → Finset Sweep.Site}
    {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {r l e a δ η K b C d : ℝ} {z : ℂ} {ω : Circle × ℂ}

open Slot.Step
variable {A B H G X Z : Set ℂ} {F : Frame}
variable {s t : ℝ} {j : Side}

namespace Tilt

variable (g : Tilt s) (j : Side)

theorem window_rotated (a : Circle) (ha : Sweep.Window A) :
    Sweep.Window (rotation a ⁻¹' A) := by
  refine ⟨ha.measurable.preimage (rotation a).continuous.measurable,?_⟩
  obtain ⟨M,hM⟩ := ha.bounded.exists_norm_le
  exact isBounded_iff_forall_norm_le.mpr ⟨M,fun z hz =>
    ((rotation a).norm_map z).ge.trans (hM _ hz)⟩

theorem window (ha : Sweep.Window A) : Sweep.Window (g.chart j ⁻¹' A) :=
  Leg.window_view j (window_rotated _ ha)

theorem mean (S : Finset Sweep.Site → ℝ) (ha : Sweep.Window A) :
    average S (Leg.view j ⁻¹' (g.chart j ⁻¹' A)) = average S A := by
  refine average_rotate S ha (Leg.window_view j (g.window j ha)) (g.axis j) ?_
  intro z
  simp only [mem_preimage,chart,Leg.view_twice]

theorem transfer (S : Finset Sweep.Site → ℝ)
    (hz : Sweep.Window Z) (ha : Sweep.Window A) (hb : Sweep.Window B) :
    toll S (Leg.view j ⁻¹' (g.chart j ⁻¹' Z)) (Leg.view j ⁻¹' (g.chart j ⁻¹' A))
      (Leg.view j ⁻¹' (g.chart j ⁻¹' B)) = toll S Z A B := by
  rw [toll,toll,← preimage_sdiff,← preimage_sdiff,← preimage_sdiff,← preimage_sdiff,
    g.mean j S ha,g.mean j S hb,g.mean j S (hz.sdiff hb),g.mean j S (hz.sdiff ha)]

theorem bound (hr : 0 < r) (hc : 0 < C) (hd : 0 < d)
    (h : Jump.BoundTo S C d (r/2)) (hm : StripEntropy S b) (he : ExteriorMonotone S)
    (hz : Sweep.Window Z) (ha : Sweep.Window A) (hb : Sweep.Window B)
    (ha' : A ⊆ Z) (hb' : B ⊆ Z)
    (hf : Leg.Fit r s (g.chart j ⁻¹' Z) (g.chart j ⁻¹' A) (g.chart j ⁻¹' B)) :
    toll S Z A B ≤ (3072*C + 43520*b*d^2)*s := by
  rw [← g.transfer j S hz ha hb]
  exact Leg.bound j hr g.positive g.small hc hd h hm he
    (g.window j hz) (g.window j ha) (g.window j hb) (preimage_mono ha') (preimage_mono hb') hf

end Tilt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening
end
