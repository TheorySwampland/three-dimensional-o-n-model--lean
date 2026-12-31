module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Rail.Band.Cover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The higher comparison arc still lies in the old front on
the moving side. When the two tangent signs differ, separate
the points that have already entered the new circular cap from
those that are only in the larger envelope. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail.Band

open Real Set Biarc Wing Tip
open scoped RealInnerProductSpace

namespace Plan

variable {e θ r h d q w : ℝ} {z : ℂ} (p : Plan e θ r h d q w)
include p

theorem high_depth (hz : z ∈ p.fresh.lower (high e θ r) w (thick d q))
    (ht : coord p.fresh (stereo z) ≤ 0) (hd : ‖stereo z-p.fresh.base‖ ≤ 20*d) :
    thick d q < p.fresh.score (high e θ r).1 (stereo z) := by
  have hu := p.fresh.panel_depth (show stereo z ∈ p.fresh.panel (high e θ r) (thick d q)
    from hz.2.resolve_left fun hh => (p.short hd).1.not_ge (le_of_lt hh))
  unfold Frame.depth at hu
  unfold coord at ht
  rwa [ite_eq_left ht] at hu

theorem high_after :
    p.fresh.lower (high e θ r) w (thick d q) ∩ gate p.old 0 ⊆ front (θ,r) h d (2*q) := by
  rintro z ⟨hz,hg⟩
  have hs := p.fresh.panel_depth (show stereo z ∈ p.fresh.panel (high e θ r) 0 from hz.1.2)
  unfold Frame.depth at hs
  by_cases ht : 0 < coord p.fresh (stereo z)
  · have ht' : 0 < ⟪p.fresh.tangent,stereo z⟫ := ht
    rw [ite_eq_right ht'.not_ge] at hs
    refine p.captured (c := 6) hz hs ?_
    rw [Frame.depth,Frame.depth,ite_eq_right ht'.not_ge,ite_eq_right ht'.not_ge]
    exact le_rfl
  have hv := le_of_not_gt ht
  rw [ite_eq_left (show ⟪p.fresh.tangent,stereo z⟫ ≤ 0 from hv)] at hs
  have hu := p.short_sector hg hv
  have hd : ‖stereo z-p.fresh.base‖ ≤ 2*w := le_of_lt hz.1.1
  by_cases hh : 0 < p.fresh.score (bend r) (stereo z)
  · by_contra hn
    have hn' : z ∉ front (θ,r) h d (2*d) :=
      fun h' => h'.elim (fun ho => hn (.inl ho)) (fun hx => hu.1.not_gt hx.2)
    have h₁ : d ∈ Ioc (0:ℝ) (2*d) := ⟨p.time.1,by linarith only [p.time.1]⟩
    have h₂ := gain_of_front p.angle p.radius h₁
      (by linarith only [p.size,p.time.2,p.span]) p.arc.1 (p.into_new hh) hn'
    have hi : p.fresh.depth (bends e θ r) (stereo z) < 20*d*(2*d) :=
      h₂.depth p.sign (by linarith only [p.size] : 2*w ≤ 1/100) hd
    rw [Frame.depth,ite_eq_left (show ⟪p.fresh.tangent,stereo z⟫ ≤ 0 from hv)] at hi
    have hm : ‖stereo z-p.fresh.base‖ ≤ 8*d := by
      linarith only [p.close_gain hz.1.1 h₂]
    have hx := p.high_depth hz hv (hm.trans (by linarith only [p.time.1]))
    change thick d q < p.fresh.score ((bends e θ r).1 + 6) (stereo z) at hx
    rw [p.fresh.score_chord _ (stereo_unit z)] at hx hi
    linarith only [hi,hx,p.clearance,pow_le_pow_left₀ (norm_nonneg _) hm 2,sq_nonneg d]
  have hy : between p.fresh (bend r) (high e θ r).1 (stereo z) := ⟨le_of_not_gt hh,hs⟩
  have hb := band_chord p.bend_bound p.high_bound (stereo_unit z)
    (hd.trans (by linarith only [p.size])) hy
  have hm : ‖stereo z-p.fresh.base‖ ≤ 6*d := by linarith only [hb,hu.2]
  have hx := p.high_depth hz hv (hm.trans (by linarith only [p.time.1]))
  have hn := le_of_not_gt hh
  rw [p.fresh.score_chord _ (stereo_unit z)] at hx hn
  exfalso
  linarith only [hn,hx,p.clearance,pow_le_pow_left₀ (norm_nonneg _) hm 2,sq_nonneg d,
    mul_le_mul_of_nonneg_right (abs_le.mp p.high_bound).2 (sq_nonneg ‖stereo z-p.fresh.base‖),
    mul_le_mul_of_nonneg_right (abs_le.mp p.bend_bound).1 (sq_nonneg ‖stereo z-p.fresh.base‖)]

end Plan

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail.Band
end
