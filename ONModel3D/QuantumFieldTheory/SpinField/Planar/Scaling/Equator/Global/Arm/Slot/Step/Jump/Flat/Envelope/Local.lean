module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Bootstrap.Peak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Wedge.Envelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Two half-disk tails are paid from one increasing budget. The vertical
depth error uses only the arm peak up to eight fifths of the scale. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Envelope

open Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Loop.Reverse.Bootstrap
open Loop.Variation

variable {S : Finset Sweep.Site → ℝ} {b K G C r e : ℝ} {v : ℝ → ℝ}

theorem local_le (hs : StripEntropy S b) (he : ExteriorDecay S) (hk : 0 ≤ K)
    (hh : Step.HalfBound S K) (hex : ExteriorMonotone S) (hf : Inner.FlipInvariant S)
    (hG : 0 ≤ G) (hgap : ∀ u > (0:ℝ), u * stripGap S u ≤ G) (hC : 0 ≤ C)
    (hr : 0 < r) (hp : 0 < e) (ht : e ≤ r/1000)
    (hB : Pairing.broad S r e (6*r/5) - Pairing.full S r e ≤ C * √(e/r) * (1+v r))
    (hv : 0 ≤ v r) (hu : Wedge.budget S r ≤ v r) (hm : v r ≤ v (8*r/5)) :
    one S (6*r/5) (4*r) r e ≤
      (100+2*C+4*G) * (1+(peak S (8*r/5)+v (8*r/5))) * √(e/r) := by
  have h₁ := (Wedge.budget_tail hs he hk hh hr).trans hu
  have hd : 0 < r/10 := by positivity
  have h₂ := (Wedge.budget_tail hs he hk hh hd).trans
    ((Wedge.budget_mono hs he hk hh hd hr (by linarith only [hr])).trans hu)
  have h₃ : r * stripGap S (2*(6*r/5)) ≤ G := by
    linarith only [hG,hgap (2*(6*r/5)) (by positivity)]
  have h₄ := le_peak hs (show 0 < 6*r/5 by positivity) (show 6*r/5 ≤ 8*r/5 by linarith only [hr])
  have hv' := hv.trans hm
  have hP := peak_nonneg hs (show 0 < 8*r/5 by positivity)
  have ha := (div_pos hp hr).le
  have hd' : e/r ≤ √(e/r) :=
    (le_sqrt ha ha).mpr (by
      rw [sq]
      exact mul_le_of_le_one_right ha ((div_le_iff₀ hr).mpr (by linarith only [hr,ht])))
  have htail (x t : ℝ) (hx : r*x ≤ t) : e*x ≤ (e/r) * t := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hr]
    linarith only [mul_le_mul_of_nonneg_left hx hp.le]
  have hg := (htail _ _ h₃).trans (mul_le_mul_of_nonneg_right hd' hG)
  have hl := (htail _ _ h₁).trans (mul_le_mul_of_nonneg_right hd' hv)
  have hm' := (htail (Erase.tail S (r/10)) (10*v r)
    (by linarith only [h₂])).trans (mul_le_mul_of_nonneg_right hd' (by positivity))
  have ht' := mul_le_mul hd' h₄ (excess_nonneg hs.submod hs.translate hs.nonneg _
    (by positivity)) (sqrt_nonneg _)
  have hq := sqrt_nonneg (e/r)
  have hfin := Pairing.bound hs hex he hf hk hh hr hp ht
  refine hfin.trans ?_
  have hy := mul_le_mul_of_nonneg_right hm hq
  have hy' := mul_le_mul_of_nonneg_left hm (mul_nonneg hC hq)
  linarith only [ht',hB,hg,hl,hm',hy,hy',hq,
    mul_nonneg hq hP,mul_nonneg hq hv',mul_nonneg (mul_nonneg hC hq) hP,
    mul_nonneg (mul_nonneg hG hq) hP,mul_nonneg (mul_nonneg hG hq) hv']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Envelope
end
