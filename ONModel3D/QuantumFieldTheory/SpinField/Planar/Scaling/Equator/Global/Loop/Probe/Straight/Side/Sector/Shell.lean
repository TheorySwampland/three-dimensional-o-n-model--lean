module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Sector.ShellSize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Sector.Angle
public import UniqueCFT.Entropy.Inner.Far.Gap
public import UniqueCFT.Entropy.Inner.Far.Polar
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compare the one-sector loss with the observed column gap, the signed disk
entry and the straight-arm integral in the same normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side.Sector

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Sweep.Inner
open UniqueCFT.Selection UniqueCFT.Selection.WingMotion

open UniqueCFT.Entropy.Sweep.Inner.Far UniqueCFT.Entropy.Sweep.Inner.Polygon

variable {S : Finset Sweep.Site → ℝ} {M β b θ m t : ℝ}



theorem shell_point (hs : StripEntropy S M) (hβ : β ∈ Ioc (0:ℝ) (1/1000000)) (hb : b ∈ Ioc 0 (β/4))
    (hθ : θ ∈ Sector.core (β/4) b) (r : ℝ) (hr : 0 < r) :
    shell S (armLength 8) β r b θ ≤
      2*b * (r^2 * columnPrice S β b r θ +
        r^2 * (rootCost S (back (8*reach b) (tilt b) r) (capPoint r 0 θ) -
          rootCost S (pair β b r) (capPoint r 0 θ))) := by
  have hx := (Sector.core_shift (by linarith only [hβ.2]) hb.1 hθ).1
  have hh := Sector.core_subset hb.1 hθ
  have hy : θ - tilt b ∈ Ioo 0 π :=
    ⟨hx.1,hx.2.trans_lt (by linarith only [hh.2,hβ.2,pi_gt_three])⟩
  have hd := back_drop hs hr hy (8*reach b)
  have hg := rootCost_antitone hs.submod hs.site
    (window_back (8*reach b) (tilt b) r).measurable (window_pair β b r).measurable
    subset_union_left (capPoint r 0 θ)
  rw [shell]
  refine mul_le_mul (le_min_iff.mp hθ.2).1 (max_le ?_ ?_) (le_max_left _ _)
    (mul_nonneg two_pos.le hb.1.le)
  · exact add_nonneg (mul_nonneg (sq_nonneg _) (columnPrice_nonneg _ _ _ _ _))
      (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hg))
  change r^2 * Shoulder.isolated S r (β/2) θ -
    r^2 * capDrop S r (8*reach b) (θ-tilt b) ≤ _
  rw [←hd,←mul_sub,←mul_add,Shoulder.isolated,sub_sub_sub_cancel_left,columnPrice]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg r)
  refine le_trans ?_ (add_le_add_left (le_max_right _ _) _)
  exact le_of_eq (by ring)

theorem shell_bound (hs : StripEntropy S M) (hf : FlipInvariant S) (he : ExteriorDecay S) (hβ : β ∈ Ioc (0:ℝ) (1/1000000)) (hb : b ∈ Ioc 0 (β/4)) (t : ℝ) :
    let r := exp t
    shellLog S (armLength 8) β b t ≤
      2*b * (r^2*columnGap S β b r +
        r^2*arcEntry S (8*reach b) (tilt b) (3*β/8) (skew β) r +
        8/β * farLog S (1/128) β t) := by
  intro r
  let P := back (8*reach b) (tilt b) r
  let R := outgoing (8*reach b) (tilt b) (3*β/8) (skew β) r
  have hsub : sectionArc β b ⊆ Ioo (-π) π := by
    intro θ hθ
    have he := Sector.core_subset hb.1 (show θ ∈ Sector.core (β/4) b from hθ)
    exact ⟨(neg_lt_zero.mpr pi_pos).trans he.1,by linarith only [he.2,hβ.2,pi_gt_three]⟩
  have hi := shell_integrable hs (armLength_measurable 8) β r hb.1
    (show 0 ≤ β/4 by linarith only [hβ.1])
  have hj := (integrable_columnPrice hs.site β b r).const_mul (r^2)
  have hk : IntegrableOn (fun θ => r^2 * (rootCost S P (capPoint r 0 θ) -
      rootCost S (P ∪ R) (capPoint r 0 θ))) (sectionArc β b) :=
    ((armGain_integrable hs.site (window_back _ _ _) (window_outgoing _ _ _ _ _)
      r).mono_set hsub).const_mul _
  have hint := Integrable.const_mul (Integrable.add hj hk) (2*b)
  have hbd := integral_mono_ae hi hint
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hθ => shell_point hs hβ hb hθ r (exp_pos _))
  simp only [Pi.add_apply] at hbd
  rw [show Sector.core (β/4) b = sectionArc β b by rfl, integral_const_mul,
    integral_add hj hk,integral_const_mul,integral_const_mul] at hbd
  rw [add_assoc]
  exact hbd.trans (mul_le_mul_of_nonneg_left (add_le_add_right (angle_bound hs hf he hβ hb t) _)
    (mul_nonneg two_pos.le hb.1.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side.Sector
end
