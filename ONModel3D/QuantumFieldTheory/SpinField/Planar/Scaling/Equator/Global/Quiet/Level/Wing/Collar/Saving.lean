module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Collar.Width
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the ordinary estimate below the truncation scale and the
strong comparison above it. Both bounds are uniform in the
physical radius and in the sign of the chosen frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing.Collar

open Real Set Biarc
open Strong.Hinge (Priced)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H} {ξ : ℝ → H}
    {T C w l t r δ l₀ b ε : ℝ}

local notation "𝓜" => planeNet G.net

theorem saving (s : Setting G ξ T C) (hp : Priced (ξ T) 𝓜 l₀ δ C)
    (ht : Duration t) (ht' : t ≤ 1/10^16) (hw : Size l₀ δ r w) (hl : Size l₀ δ r l)
    (h : Width l b δ) (hε : ε ∈ Icc (0:ℝ) l) (he : Strong.Estimates (ξ T) 𝓜 48 b ε) :
    Tip.Total (ξ T) 𝓜 t w (10^96*(C+1)*min (weight w) (weight l)) := by
  have hc := s.pos
  have hv := weight_pos hw.unit
  have hu := weight_pos hl.unit
  intro e he'
  have h₁ := Wing.total s hp ht ht' hw e he'
  by_cases hi : w ≤ l
  · rw [min_eq_left (weight_mono hw.small.1 hi hl.unit.2)]
    refine h₁.trans (ENNReal.ofReal_le_ofReal ?_)
    have hh := mul_nonneg hc hv.le
    unfold weight at hh hv ⊢
    linarith only [hh,hv]
  rw [min_eq_right (weight_mono hl.small.1 (le_of_not_ge hi) hw.unit.2)]
  by_cases hj : w ≤ 1000*l
  · refine h₁.trans (ENNReal.ofReal_le_ofReal ?_)
    have hh := mul_le_mul_of_nonneg_left ((weight_mono hw.small.1 hj
      (by linarith only [h.unit.2])).trans (weight_dilate h.unit.1)) hc
    have hn := mul_nonneg hc hu.le
    unfold weight at hh hn hu ⊢
    linarith only [hh,hn,hu]
  have h₂ : Room w l b := ⟨hw.small,⟨h.unit.1,by linarith only [lt_of_not_ge hj]⟩,h.pos,h.narrow⟩
  refine (h₂.total s hp ht ht' hl hε.1 he (by positivity) (h.display_cost hp hc hl) e he').trans
    (ENNReal.ofReal_le_ofReal ?_)
  linarith only [mul_nonneg hc hu.le,hu,hε.2,length_weight hl.unit]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing.Collar
end
