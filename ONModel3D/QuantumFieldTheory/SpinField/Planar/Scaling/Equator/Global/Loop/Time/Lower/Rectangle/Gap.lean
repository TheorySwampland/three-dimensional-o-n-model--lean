module

public import UniqueCFT.Entropy.Strip.Upper
public import UniqueCFT.Entropy.Loop.Rate
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Control a strip gap by rectangles with strict interior margins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Rectangle

open Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b C K d θ N D : ℝ}

theorem shift (hs : StripEntropy S b) (hx : ∀ t, pairLog S t ∈ Icc 0 K)
    (hn : 0 < N) (hθ : 0 < θ) :
    N * stripGap S (2*N) ≤ N * stripGap S ((2+4*θ)*N) + 8*θ*K := by
  have h₁ := (hx (log (N/2))).2
  have h₂ := (hx (log N)).1
  rw [pairLog,exp_log (half_pos hn),mul_div_cancel₀ N two_ne_zero] at h₁
  rw [pairLog,exp_log hn] at h₂
  have h₃ : 2*N < (2+4*θ)*N := mul_lt_mul_of_pos_right (by linarith) hn
  have hc := (stripRate_concave hs.submod hs.translate hs.nonneg hs.site).slope_anti_adjacent
    (show N ∈ Ioi 0 from hn) (show (2+4*θ)*N ∈ Ioi 0 from show 0 < (2+4*θ)*N by positivity)
    (show N < 2*N by linarith only [hn]) h₃
  rw [show (2+4*θ)*N - 2*N = 4*θ*N by ring, show 2*N-N = N by ring,
    div_le_div_iff₀ (by positivity) hn] at hc
  unfold stripGap at *
  linarith only [hc,mul_le_mul_of_nonneg_left h₁ hθ.le,
    mul_le_mul_of_nonneg_left h₂ hθ.le]

/-- Depth, length and separation leave strict space on every side
inside the target pair with depth D, length D² and gap two. -/
def inner (S : Finset Sweep.Site → ℝ) (N D θ : ℝ) :=
  stripMI S ((D/2+2*θ)*N) ((D^2-D/2+2*θ)*N) ((2+2*θ)*N)

private theorem depth (hs : StripEntropy S b) (he : BufferedExterior S C d)
    (hp : SeparatedStrips S C d) (hc : StripPartition S C d)
    (hn : 0 < N) (hD : 16 ≤ D) (hθ : θ ∈ Ioc (0:ℝ) (1/8)) (hd : d ≤ θ*N) :
    N * stripGap S ((2+4*θ)*N) * (D^2-D) ≤ inner S N D θ +
      16*C*(1+D/(2*θ)+2*(D-1)) + 4*C*(D-1) := by
  have ht := hθ.1
  have h₀ : 0 < D := by linarith only [hD]
  have h₁ : 0 < D^2-D := by nlinarith only [hD]
  have hu : 8*(θ*N) ≤ (2+4*θ)*N := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hθ.2]) hn.le
  have hg : (2+4*θ)*N ≤ D/2*N :=
    mul_le_mul_of_nonneg_right (by linarith only [hD,hθ.2]) hn.le
  have hl : 8 * (D/2*N) ≤ (D^2-D)*N := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hD]) hn.le
  have hd' : d ≤ D/2*N :=
    hd.trans (mul_le_mul_of_nonneg_right (by linarith only [hD,hθ.2]) hn.le)
  have h₂ := hs.gap_le_depth he hp (by positivity : 0 < (2+4*θ)*N)
    (by positivity : 0 < D/2*N) hd'
  have h₃ := hs.depth_le_partition hc (mul_pos ht hn) hd hu hg hl
  rw [show D/2*N + 2*(θ*N) = (D/2+2*θ)*N by ring,
    show (D^2-D)*N + D/2*N + 2*(θ*N) = (D^2-D/2+2*θ)*N by ring,
    show (2+4*θ)*N - 2*(θ*N) = (2+2*θ)*N by ring] at h₃
  have h₄ := mul_le_mul_of_nonneg_right (h₂.trans (add_le_add h₃ le_rfl))
    (mul_pos h₁ hn).le
  rw [show N * stripGap S ((2+4*θ)*N) * (D^2-D) =
    stripGap S ((2+4*θ)*N) * ((D^2-D)*N) by ring]
  refine h₄.trans_eq ?_
  rw [← add_div, add_mul, div_mul_cancel₀ _ (mul_pos h₁ hn).ne']
  unfold inner
  field_simp
  ring

theorem measured (hs : StripEntropy S b) (he : BufferedExterior S C d)
    (hp : SeparatedStrips S C d) (hc : StripPartition S C d)
    (hx : ∀ t, pairLog S t ∈ Icc 0 K) (hk : 0 ≤ K) (hC : 0 ≤ C)
    (hn : 0 < N) (hD : 16 ≤ D) (hθ : θ ∈ Ioc (0:ℝ) (1/8)) (hd : d ≤ θ*N) :
    N*stripGap S (2*N) * D^2 ≤ inner S N D θ +
      8*θ*K*D^2 + (K + 36*C + 8*C/θ)*D := by
  have h₀ : 0 < D := by linarith only [hD]
  have ht := hθ.1
  have hu := (hx (log N)).2
  rw [pairLog,exp_log hn] at hu
  have h₁ := depth hs he hp hc hn hD hθ hd
  have h₂ := mul_le_mul_of_nonneg_right (shift hs hx hn ht)
    (by nlinarith only [hD] : 0 ≤ D^2-D)
  have h₃ : 16*C*(1+D/(2*θ)+2*(D-1)) + 4*C*(D-1) =
      (36*C + 8*C/θ)*D - 20*C := by field_simp; ring
  linarith only [h₁,h₂,h₃,hC,mul_le_mul_of_nonneg_right hu h₀.le,
    show 0 ≤ θ*K*D by positivity]

end Rectangle

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
