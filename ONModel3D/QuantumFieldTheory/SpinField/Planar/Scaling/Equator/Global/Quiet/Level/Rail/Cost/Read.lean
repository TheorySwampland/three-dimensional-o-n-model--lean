module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Rail.Cost.Arc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Read the band estimates at any fixed source strength and
send the longitude increment to zero after fixing the band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail.Cost

open Real Set Filter Biarc
open Tip (Total Allow)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal Topology

structure Readings {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : Ground H) (ξ : ℝ → H) (T m l u A C : ℝ) : Prop where
  seam : Seamless (planeNet G.net)
  circle : Corner.Circles G
  unit : ‖G.vacuum‖ = 1
  rotations : Corner.Rotations G ξ
  vacuum : Vacuum (ξ T)
  mass : 1 ≤ m
  duration : Duration l
  scale : u ≤ 1/10^4
  first : 0 ≤ A
  second : 0 ≤ C
  outer : ∀ w ∈ Ioc 0 u, Total (ξ T) (planeNet G.net) l w (exterior A m w)
  inner : ∀ w ∈ Ioc 0 u, Bridge.Interior (ξ T) (planeNet G.net) (4*w) (interior C m w)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H} {ξ : ℝ → H}
    {T m l u A C w t d e h q : ℝ}

local notation "𝓜" => planeNet G.net

namespace Readings

variable (r : Readings G ξ T m l u A C)
include r

theorem read (hw : w ∈ Ioc (0:ℝ) u) (ht : t ∈ Ioc 0 (l/2))
    (hd : d ∈ Ioc (0:ℝ) (1/8)) (he : e^2 = 1) :
    ∃ B, Allow B (amount (exterior A m w) (interior C m w) l t d) ∧
      Pays (ξ T) 𝓜 (4*w) w t d e B := by
  have h₁ : w ∈ Ioc (0:ℝ) (1/100) := ⟨hw.1,by linarith only [r.scale,hw.2]⟩
  exact bill r.seam r.circle r.unit r.rotations r.vacuum he r.duration
    ⟨hw.1.le,by linarith only [r.scale,hw.2]⟩ hw.1 ht
    (min_pos r.mass r.first ⟨hw.1,h₁.2.trans (by norm_num)⟩)
    (r.outer w hw) (by linarith only [r.scale,hw.2]) hd
    (min_pos r.mass r.second (short_mem h₁)) (r.inner w hw)

theorem shell (hh : h ∈ Icc (0:ℝ) 1) (hq : 0 < q)
    (hw : w ∈ Ioc (0:ℝ) u) (hs : 1024*q ≤ w) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), Allow (Tip.shell (ξ T) 𝓜 h d q) (d*output A C m l q w) := by
  have hp := hw.1
  have hl := r.duration.pos
  have hz : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun d => Band.duration w d q) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Band.duration,mul_zero,zero_mul,zero_div] using
      (((hz.const_mul (512*10^6)).mul_const q).div_const (w^2))
  have hd : Tendsto (fun d => Band.drift d q) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Band.drift,mul_zero,zero_div] using ((hz.const_mul 10).div_const q)
  filter_upwards [self_mem_nhdsWithin,hz.eventually_le_const (show 0 < q/100 by positivity),
    ht.eventually_le_const (half_pos hl),hd.eventually_le_const (by norm_num : (0:ℝ) < 1/8)]
      with d h₀ h₁ h₂ h₃
  have h₀' : 0 < d := h₀
  have ha : Band.duration w d q ∈ Ioc 0 (l/2) := ⟨by unfold Band.duration; positivity,h₂⟩
  have hb : Band.drift d q ∈ Ioc (0:ℝ) (1/8) := ⟨by unfold Band.drift; positivity,h₃⟩
  obtain ⟨B,hB,hB'⟩ := r.read hw ha hb (one_pow 2)
  obtain ⟨D,hD,hD'⟩ := r.read hw ha hb (by norm_num : (-1:ℝ)^2 = 1)
  rw [← amount_eq hl hp hq]
  refine (hB.add hD).mono ?_
  rintro ⟨θ,v⟩ hz'
  exact Band.shell_price ⟨one_pow 2,hz'.1,hz'.2,hh,⟨h₀',h₁⟩,hq,hs,hw.2.trans r.scale⟩
    r.seam r.rotations r.vacuum hB' hD'

end Readings

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail.Cost
end
