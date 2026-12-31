module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Tip.Terminal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The coarse two-arc estimate. A fixed common duration and
all sufficiently small chamber radii work for both orientations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing

open Set Real Filter MeasureTheory Biarc
open Strong.Hinge (Priced)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped ENNReal Topology

theorem short_duration : ∃ l ∈ Ioc (0:ℝ) (1/10^16), Duration l := by
  obtain ⟨l,hl⟩ := Biarc.duration
  let t := min l (1/10^16)
  have hp : 0 < t := lt_min hl.pos (by norm_num)
  have ht : t ≤ l := min_le_left _ _
  exact ⟨t,⟨hp,min_le_right _ _⟩,hl.time ⟨hp.le,ht⟩,hp,fun w hw r hr =>
    hl.control w hw r ⟨hr.1,hr.2.trans ht⟩⟩

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H} {ξ : ℝ → H}
    {T C w l t δ l₀ : ℝ}

local notation "𝓜" => planeNet G.net
local notation "ν" => (volume.restrict launch)

theorem total (s : Setting G ξ T C) (hp : Priced (ξ T) 𝓜 l₀ δ C)
    (hl : Duration l) (ht : l ≤ 1/10^16) (h : Size l₀ δ t w) :
    Tip.Total (ξ T) 𝓜 l w (10^92*C*w*log (exp 1/w)) := by
  have hw := h.small.1
  have hs : w ∈ Biarc.small := ⟨hw.le,by linarith only [h.small.2]⟩
  have hu : w/3 ∈ Ioc (0:ℝ) w := ⟨by positivity,by linarith only [hw]⟩
  obtain ⟨u,hm,ha,hi⟩ := receipt hl hs (h.shrink hu) s.pos hp
  obtain ⟨v,hv,hv',hj⟩ := arm_integral hl hs h s.pos hp (start_mem hw).2
    (by unfold start; linarith only [hw])
  intro e he
  refine le_trans (lintegral_mono_ae (g := fun p => ENNReal.ofReal (9*u p) +
    (cost (fun n => v n p) + cost (fun n => v n p))) ?_) ?_
  · filter_upwards [ae_restrict_mem compact_launch.measurableSet,ha,hv] with p h₁ h₂ h₃
    have H : Journey (Frame.origin e he) p w l := ⟨rfl,rfl,h.small,h₁,hl.pos,ht⟩
    exact H.full s h₂ h₃
  have hm' : AEMeasurable (fun p => ENNReal.ofReal (9*u p)) ν :=
    (aemeasurable_const.mul hm).ennreal_ofReal
  rw [lintegral_add_left' hm',lintegral_add_left' hv']
  refine (add_le_add hi (add_le_add hj hj)).trans ?_
  have hn := s.pos
  have h₁ := weight_pos h.unit
  have h₂ := weight_pos (show w/3 ∈ Ioc (0:ℝ) 1 from ⟨hu.1,hu.2.trans h.unit.2⟩)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hh := mul_le_mul_of_nonneg_left (weight_mono hu.1 hu.2 h.unit.2) hn
  have h₃ := mul_nonneg hn h₁.le
  unfold weight at hh h₃ ⊢
  linarith only [hh,h₃]

theorem eventual_total (s : Setting G ξ T C) (hp : Priced (ξ T) 𝓜 l₀ δ C)
    (hl : Duration l) (ht : l ≤ 1/10^16) (h₀ : 0 < l₀) (hd : 0 < δ) :
    ∀ᶠ w : ℝ in 𝓝[>] 0, Tip.Total (ξ T) 𝓜 l w (10^92*C*w*log (exp 1/w)) := by
  obtain ⟨t,hs⟩ := sizes h₀ hd
  exact hs.mono fun _ h => total s hp hl ht h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing
end
