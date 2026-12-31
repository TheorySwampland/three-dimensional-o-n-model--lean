module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Center
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The initial pair of cutoffs admits a single central reading.
Its two sides are the original arcs and its height is bounded by
the square of the disk radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing

open Real Set Metric Biarc
open Pivot.Tent (window Slice)
open scoped RealInnerProductSpace

namespace Journey

variable {f g k j : Frame} {p : ℝ × ℝ} {w l a b : ℝ} {z : ℂ}

def initial (f k j : Frame) (p : ℝ × ℝ) (w l : ℝ) :=
  stage k j (start w) (start w) (old f p w) (fresh f p w l)

variable (h : Journey f p w l) (c : Center f g a b w (old f p w))
    (hk : End f k p.1 w (-1)) (hj : End f j p.2 w 1)

include h c hk hj

theorem narrow (hz : z ∈ initial f k j p w l) (hn : z ∉ old f p w) :
    |coord g (stereo z)| ≤ 2*w/10^6 := by
  obtain ⟨hu,hl,hr⟩ := hz.resolve_left hn
  have hd : ‖stereo z-f.base‖ ≤ w := le_of_lt hu.1
  change coord k (stereo z) < w/10^6-w at hl
  change coord j (stereo z) < w/10^6-w at hr
  rw [c.side]
  have hh := mul_le_mul_of_nonneg_right h.size.2 h.size.1.le
  exact abs_le.mpr (by constructor <;> linarith only [hl,hr,hh,h.size.1,
    (abs_le.mp (hk.project hd)).1,(abs_le.mp (hj.project hd)).1])

theorem added :
    initial f k j p w l \ closure (old f p w) ⊆ window g 0 (w/3) := by
  intro z hz
  have hn : z ∉ old f p w := fun h => hz.2 (subset_closure h)
  have hu : z ∈ fresh f p w l := stage_subset h.mono hz.1
  have hs : g.score b (stereo z) ≤ 0 := le_of_not_gt
    (fun hb => hn ((c.test z hu.1).mpr (.inl hb)))
  rw [g.score_chord b (stereo_unit z),c.normal,c.base] at hs
  have hd : ‖stereo z-f.base‖ ≤ w := le_of_lt hu.1
  have hi := pow_le_pow_left₀ (norm_nonneg _) hd 2
  have hy : |⟪g.normal,stereo z⟫| ≤ 10*w^2 := by
    rw [c.normal]
    exact abs_le.mpr ⟨by linarith only [hs,hi,sq_nonneg w,
      mul_le_mul_of_nonneg_right (abs_le.mp c.floor).1 (sq_nonneg ‖stereo z-f.base‖)],h.upper hu⟩
  change ‖stereo z-Pivot.center g 0‖ < 2*(w/3)
  refine (Pivot.Tent.coordinate_bound g 0 (stereo z)).trans_lt ?_
  rw [chord g.norm_base (stereo_unit z),c.base,abs_of_nonneg (by positivity),sub_zero]
  have hh := h.narrow c hk hj hz.1 hn
  unfold coord at hh
  linarith only [hi,hy,hh,h.size.1,mul_le_mul_of_nonneg_right h.size.2 h.size.1.le]

theorem first_slice : Slice g a b 0 (w/3) (old f p w) (initial f k j p w l) := by
  constructor
  · exact fun z hz hh => (c.test _ (c.window h.size.1 hz)).mpr (.inl hh)
  · exact fun z hz ht hh => (c.test _ (c.window h.size.1 hz)).mpr (.inr ⟨ht,hh⟩)
  · intro z hz hd ht
    by_cases hn : z ∈ old f p w
    · exact ((c.test z (c.window h.size.1 hd)).mp hn).elim (fun hb =>
        hb.trans_le (Pivot.Tent.score_order _ c.order.le (stereo_unit z))) And.right
    have hh := h.narrow c hk hj hz hn
    unfold coord at hh
    linarith only [ht,h.size.1,(abs_le.mp hh).1]
  · intro z hz hd ht
    by_cases hn : z ∈ old f p w
    · exact ((c.test z (c.window h.size.1 hd)).mp hn).resolve_right fun he => by
        have hi := he.1
        unfold coord at hi
        linarith only [ht,hi,h.size.1]
    have hh := h.narrow c hk hj hz hn
    unfold coord at hh
    linarith only [ht,h.size.1,(abs_le.mp hh).2]
  intro z hz _
  have hu : z ∈ fresh f p w l := stage_subset h.mono hz
  have hd : ‖stereo z-f.base‖ ≤ w := le_of_lt hu.1
  rw [g.score_chord b (stereo_unit z),c.normal,c.base]
  linarith only [h.upper hu,pow_le_pow_left₀ (norm_nonneg _) hd 2,
    mul_le_mul_of_nonneg_right (abs_le.mp c.floor).1 (sq_nonneg ‖stereo z-f.base‖),sq_nonneg w]

end Journey

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing
end
