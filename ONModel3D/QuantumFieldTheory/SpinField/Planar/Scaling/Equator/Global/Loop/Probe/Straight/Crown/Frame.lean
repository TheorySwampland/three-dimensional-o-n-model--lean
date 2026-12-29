module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Crown.Disk
public import UniqueCFT.Entropy.Inner.Rectangle.Clip

/-! Read each fixed frame along the same exhaustion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Crown

open Filter MeasureTheory
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Partition UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner.Polygon UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle
open Window.Pulse

variable {S : Finset Sweep.Site → ℝ}
    {U : ℕ → Finset Sweep.Site} {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {ω : Circle × ℂ} {A B D : Set ℂ}

theorem clip_eventually (h : Tube.Box S U R) (ha : Bornology.IsBounded A) (ω : Circle × ℂ) :
    ∀ᶠ k in atTop, clip (U k) (position ω) A = sites ω A := by
  filter_upwards [h.grow.eventually_ge_atTop (sites ω A)] with k hk
  ext i
  rw [mem_clip,← mem_sites ha]
  exact and_iff_right_of_imp fun hi => hk hi

theorem frame_limit (h : Tube.Box S U R) (ha : Window A) (hb : Window B)
    (hd : Window D) (ω : Circle × ℂ) :
    Tendsto (fun k => cmi (R k ∅) (clip (U k) (position ω) A)
      (clip (U k) (position ω) B) (clip (U k) (position ω) D)) atTop
      (𝓝 (cmi S (sites ω A) (sites ω B) (sites ω D))) := by
  refine Tendsto.congr' ?_ (((h.read _).add (h.read _)).sub (h.read _) |>.sub (h.read _))
  filter_upwards [clip_eventually h ha.bounded ω,clip_eventually h hb.bounded ω,
    clip_eventually h hd.bounded ω] with k h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Crown
end
