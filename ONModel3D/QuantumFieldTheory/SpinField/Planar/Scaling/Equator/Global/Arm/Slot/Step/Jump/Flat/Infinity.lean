module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Infinity.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Infinity.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Infinity.Compare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Removal of the residual price at infinite width

After the two buffers fill the plane, enlarge the test to a symmetric
one on a longer interval. Both ends of its moving front recover half
the strip ceiling. Weak monotonicity gives the opposite inequality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Infinity

open MeasureTheory Set Filter Real
open scoped Topology ComplexConjugate
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder.Corner TwoSided

variable {S : Finset Sweep.Site → ℝ} {b R e p d L K : ℝ}



theorem nonneg (hs : StripEntropy S b) (he : ExteriorMonotone S) (R e : ℝ) :
    0 ≤ Pairing.full S R e + Pairing.cover S R e := by
  refine ge_of_tendsto ((Pairing.diagonal_tendsto hs he R e).add
    (Pairing.cover_tendsto hs he R e)) (.of_forall fun W => ?_)
  refine ge_of_tendsto ((Pairing.base_tendsto hs he R e W W).add
    (Pairing.roof_tendsto hs he R e W W)) (.of_forall fun H => ?_)
  rw [← Pairing.one_eq]
  apply Buffer.nonneg he (window_bar ..) (window_bottom ..)
    ((window_top ..).sdiff (window_bar ..)) (disjoint_left.mpr fun _ hx hd => hd.2 hx)
  refine disjoint_left.mpr fun z hz hu => (show z.im < 0 from hz.2).not_ge ?_
  exact hu.elim (fun h => h.2.1) (fun h => h.1.2)

theorem vanish (hs : StripEntropy S b) (he : ExteriorMonotone S)
    (hext : ExteriorDecay S) (hf : Inner.FlipInvariant S) (hK : 0 ≤ K)
    (hh : Step.HalfBound S K) (hr : 0 < R) (hp : 0 < e) :
    Pairing.full S R e + Pairing.cover S R e = 0 := by
  refine le_antisymm ?_ (nonneg hs he R e)
  have ha : 0 < 10*e := by positivity
  have ht := (tendsto_const_nhds (x := 2*stripCeiling S)).sub
    ((lowerFee_limit hs hext hf hK hh ha).const_mul 4)
  have hv := ht.const_mul (2*e)
  rw [show 2*stripCeiling S - 4*(stripCeiling S/2) = 0 by ring,mul_zero] at hv
  refine ge_of_tendsto hv ?_
  filter_upwards [(width_half ha).eventually_ge_atTop (R+1000*e)] with n hn
  have hl : R ≤ width (10*e) n := by linarith only [hn,hr,hp]
  have hw : e ≤ width (10*e) n / 1000 := by linarith only [hn,hr,hp]
  obtain ⟨g,hg,hc⟩ := compare hs he hf hr hp hl hw
  have hL := hr.trans_le hl
  have hu := Erase.ceiling hs hext hf hK hh (show 0 < 4*width (10*e) n by positivity)
  exact hc.trans ((reading hs he hf hu hL hp hg).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_left
      (mul_le_mul_of_nonneg_left (lowerFee_le hs hext hf hK hh (10*e) n) (by norm_num)) _)
      (by positivity)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Infinity
end
