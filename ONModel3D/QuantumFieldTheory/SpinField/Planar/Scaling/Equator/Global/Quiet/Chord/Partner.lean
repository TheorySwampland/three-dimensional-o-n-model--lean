module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Chord.Wing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The sampled ratio covers either end of the history using a
single signed radius. The comparison wings have the exact local cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord

open Set Real
open Loop.Probe.Tip.Chart
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {p t N R r b : ℝ} {w : ℂ} {j : End}

def partner : End → ℝ → ℝ → ℝ
  | .inner, R, _ => -R
  | .outer, R, r => R+2*r

def wings : End → ℝ → ℝ → ℝ → Set ℂ
  | .inner, R, r, b => Shoulder.joint r b R b
  | .outer, R, r, b => joined r b (R+2*r) b

theorem wings_measurable (j : End) (R r b : ℝ) : MeasurableSet (wings j R r b) := by
  cases j with
  | inner => exact Shoulder.joint_measurableSet ..
  | outer => exact joined_measurableSet ..

theorem chart_radius (hp : Small p) (hN : 0 < N) (ht : t ∈ range p j) :
    let r := N*t
    let R := ratio p j t*r
    N/5 ≤ r ∧ N/5 ≤ R ∧ ArcLoop.Gap (R+r) r ∧ partner j R r = N*other p t := by
  have ht' := hp.positive ht
  have h₁ := mul_le_mul_of_nonneg_left (hp.radius ht).1 hN.le
  have h₂ := mul_le_mul_of_nonneg_left (hp.radius ht).2 hN.le
  dsimp only
  refine ⟨by linarith only [h₁],?_⟩
  cases j with
  | inner =>
    have he : ratio p .inner t * (N*t) = -(N*other p t) := by
      rw [ratio]
      field_simp
    have hs := mul_le_mul_of_nonneg_left (negative hp ht).2 hN.le
    rw [he,partner,neg_neg]
    exact ⟨by linarith only [hs,hN],⟨mul_pos hN ht',by linarith only [hs,h₂,hN]⟩,rfl⟩
  | outer =>
    have he : ratio p .outer t * (N*t) = N*other p t - 2*(N*t) := by
      rw [ratio]
      field_simp
    have hs := mul_le_mul_of_nonneg_left (positive hp ht).1 hN.le
    have hu := mul_le_mul_of_nonneg_left (outer_mem ht).2 hN.le
    rw [he,partner,sub_add_cancel]
    exact ⟨by linarith only [hs,hu,hN],⟨mul_pos hN ht',by linarith only [hs,hu,hN]⟩,rfl⟩

theorem wings_local (hN : 0 < N) (hr : N/5 ≤ r) (hR : N/5 ≤ R)
    (hu : ‖w‖ ≤ (1/5)*N) (ht : ‖w‖ ≤ (tan (b/2)^2/5)*N) (j : End) :
    w ∈ wings j R r b ↔ w ∈ localSet r (partner j R r) := by
  have hy : |w.im| ≤ N/5 := (Complex.abs_im_le_norm _).trans
    (hu.trans_eq (by ring))
  have hh (x : ℝ) (hx : N/5 ≤ x) : |w.im| ≤ x*tan (b/2)^2 :=
    (Complex.abs_im_le_norm _).trans <| ht.trans <|
      (by rw [show tan (b/2)^2/5*N = N/5*tan (b/2)^2 by ring]
          exact mul_le_mul_of_nonneg_right hx (sq_nonneg _))
  have hp : 0 < r := by linarith only [hr,hN]
  have hq : 0 < R := by linarith only [hR,hN]
  cases j with
  | inner => exact mixed_local hp hq (hy.trans hr) (hh _ hr) (hy.trans hR) (hh _ hR)
  | outer =>
    have ho : N/5 ≤ R+2*r := by linarith only [hR,hp]
    exact same_local hp (by positivity) (hy.trans hr) (hh _ hr) (hy.trans ho) (hh _ ho)

theorem wings_match (hp : Small p) (hb : p ≤ 1/100000)
    (hN : 0 < N) (ht : t ∈ range p j) (hu : 32*p ≤ tan (b/2)^2/5) :
    Matches p N t (motion p N t ⁻¹' wings j (ratio p j t*(N*t)) (N*t) b) := by
  obtain ⟨hr,hR,_,hs⟩ := chart_radius hp hN ht
  apply recognize hp hb hN ht (wings_measurable ..) (le_refl (32*p))
  intro w hw
  rw [wings_local hN hr hR (hw.trans (mul_le_mul_of_nonneg_right
    (by linarith only [hb]) hN.le)) (hw.trans (mul_le_mul_of_nonneg_right hu hN.le)),hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord
end
