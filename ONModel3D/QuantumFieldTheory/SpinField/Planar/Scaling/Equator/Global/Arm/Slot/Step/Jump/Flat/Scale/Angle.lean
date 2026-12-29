module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Angle.Flux
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Angle.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Angle.Partition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Path
import Mathlib.Tactic.Linarith

/-! Increase the lower slope at each right endpoint of the partition.
The extra increment is nonnegative, so the finite action covers the
entire diagonal integral. The right-angle estimate pays for the final
action uniformly in the two horizontal truncations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Angle

open MeasureTheory Filter Real Set
open scoped Topology ComplexConjugate
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided Shoulder.Corner

open Incidence (W)

variable {S : Finset Sweep.Site → ℝ} {M K b N T A B : ℝ} {Y : ℝ → ℝ}

theorem finite (hs : StripEntropy S M) (hAB : A ≤ B) (hb : b ∈ Ioc (0:ℝ) (1/100))
    (hN : 0 < N) (hT : N ≤ T) :
    (∫ t in Ioo (1/10:ℝ) (1/5), row S b N T A B t t) ≤
      W S T T (tan (1/5-b)) A B (Path.bend b N (1/5)) := by
  let w := fun t => W S T T (tan (t-b)) A B (Path.bend b N t)
  have ht := hN.trans_le hT
  have hn : 0 ≤ w (1/10) := W_nonneg hs (Path.bend_profile T b N (1/10)).1 _ _ _ _ _
  refine le_trans ?_ (sub_le_self (w (1/5)) hn)
  refine diagonal (by norm_num : (1/10:ℝ) ≤ 1/5)
    (fun s => measurable_row S b N T A B (measurable_const (a := s)))
    (row_bound hs.site b N T A B) (row_right hs hb N T A B) ?_
  intro p q hp hpq hq
  have h := Path.bend_action hs ht ht hAB hb hN hT hp hpq hq (tan (q-b))
  exact h.trans (sub_le_sub_left (W_mono hs ht ht (Path.bend_profile T b N p)
    (slope_mono hb hp hpq hq) A B) _)

theorem bound (hs : StripEntropy S M) (hf : Inner.FlipInvariant S) (he : ExteriorDecay S)
    (hK : 0 ≤ K) (hh : Step.HalfBound S K) (hA : 0 < A)
    (hb : b ∈ Ioc (0:ℝ) (1/100)) (hN : 0 < N)
    (hY : ∀ r ∈ Icc (b*A) (4*A), ∀ H > 0, stripGap S r + Force.F S r H (r/4) ≤ Y r)
    (hi : IntegrableOn Y (Ioo (b*A) (4*A))) :
    (∫ t in Ioo (1/10:ℝ) (1/5), ∫ l in Ioo 0 N,
      l * (Pose.H S b (b*A) N t l - Pose.H S b (4*A) N t l)) ≤
        ∫ r in Ioo (b*A) (4*A), Y r := by
  have ha := mul_pos hb.1 hA
  have hb' : b*A ≤ 4*A := mul_le_mul_of_nonneg_right (by linarith only [hb.2]) hA.le
  refine le_of_tendsto (integral_limit hs hb ha (ha.trans_le hb') N) ?_
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (4*A)] with T ht hr
  have ht' := hN.trans_le ht
  exact (finite hs hb' hb hN ht).trans
    (W_bound hs (Erase.ceiling hs he hf hK hh ht') hA hb hr ht' N hY hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Angle
end
