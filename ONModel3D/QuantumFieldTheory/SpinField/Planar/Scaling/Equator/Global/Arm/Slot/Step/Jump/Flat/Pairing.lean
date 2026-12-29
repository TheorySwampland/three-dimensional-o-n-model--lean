module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Infinity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Pairing.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Pairing.Depth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Pairing.Rectangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Pairing.Side
import Mathlib.Tactic.Linarith

/-! # Reduction of a flat band to one expanding wall

First take the depth to infinity at fixed widths. This lets the
redundancy difference use the strip rate while the two erased pieces
have a common half-disk estimate. Only then send both outer walls to
infinity and cancel the full-plane price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Pairing

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b R e l r H W M : ℝ}

variable {K : ℝ}

theorem widened (hs : StripEntropy S b) (he : ExteriorMonotone S)
    (hext : ExteriorDecay S) (hφ : Inner.FlipInvariant S) (hK : 0 ≤ K)
    (hh : Step.HalfBound S K) (hr : 0 < R) (hp : 0 < e) (ht : e ≤ R/1000)
    (hm : 6*R/5 < M) :
    one S (6*R/5) (4*R) R e + base S R e M M - roof S R e M M -
        2 * base S R e (6*R/5) M ≤
      2 * (e/R) * excess S (6*R/5) (8*(6*R/5)) +
        4 * e * stripGap S (2*(6*R/5)) + 4 * e * Erase.tail S R +
        4 * e * Erase.tail S (R/10) := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hw : R < 6*R/5 := by linarith only [hr]
  have ha : 0 < δ/4 := by positivity
  have hl := (((tendsto_const_nhds (x := one S (6*R/5) (4*R) R e)).add
    (base_tendsto hs he R e M M)).sub (roof_tendsto hs he R e M M)).sub
      ((base_tendsto hs he R e (6*R/5) M).const_mul 2)
  refine le_of_tendsto hl ?_
  filter_upwards [eventually_ge_atTop (4*R),
    rectangle hs hext hφ hK hh (hr.trans hw) hm hp ha,
    side hs hext hφ hK hh hr hm hp ha,
    Erase.deep hs hext hφ hK hh (hw.trans hm) hr (hw.trans hm).le hp _ ha]
    with H hH hrect hside herase
  have h₁ := depth hs hr hp ht hH
  rw [one_eq S (6*R/5) H R e] at h₁
  have h₂ := cut hs hφ hr hw hm hp (show 0 < H by linarith only [hH,hr])
  rw [south_swap hφ hs.translate R e M (6*R/5) H] at h₂
  change charge S (Erase.Y M R e) (Erase.D_H M R R 0 e H) (Erase.U R M e H) ≤
    2 * e * Erase.tail S R + δ/4 at herase
  linarith only [h₁,h₂,hrect,hside,herase]

theorem bound (hs : StripEntropy S b) (he : ExteriorMonotone S)
    (hext : ExteriorDecay S) (hφ : Inner.FlipInvariant S) (hK : 0 ≤ K)
    (hh : Step.HalfBound S K) (hr : 0 < R) (hp : 0 < e) (ht : e ≤ R/1000) :
    one S (6*R/5) (4*R) R e ≤
      2 * (e/R) * excess S (6*R/5) (8*(6*R/5)) +
        2 * (broad S R e (6*R/5) - full S R e) +
        4 * e * stripGap S (2*(6*R/5)) + 4 * e * Erase.tail S R +
        4 * e * Erase.tail S (R/10) := by
  have hl := (((tendsto_const_nhds (x := one S (6*R/5) (4*R) R e)).add
    (diagonal_tendsto hs he R e)).sub (cover_tendsto hs he R e)).sub
      ((wide_tendsto hs he R e (6*R/5)).const_mul 2)
  have hu := le_of_tendsto hl ((eventually_gt_atTop (6*R/5)).mono fun _ hm =>
    widened hs he hext hφ hK hh hr hp ht hm)
  linarith only [hu,Infinity.vanish hs he hext hφ hK hh hr hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Pairing
end
