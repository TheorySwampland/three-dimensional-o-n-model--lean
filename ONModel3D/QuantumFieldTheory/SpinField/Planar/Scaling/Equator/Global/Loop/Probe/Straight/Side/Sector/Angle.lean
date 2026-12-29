module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Sector.Penalty
public import UniqueCFT.Entropy.Inner.Far.Debit
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Use the actual two-arm pressure on the common arc and the signed four-window
bound at every other angle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side.Sector

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Sweep.Inner
open UniqueCFT.Selection UniqueCFT.Selection.WingMotion

open UniqueCFT.Entropy.Sweep.Inner.Far UniqueCFT.Entropy.Sweep.Inner.Polygon

variable {S : Finset Sweep.Site → ℝ} {M β b θ m t : ℝ}



private theorem angle_open {a : ℝ} (hβ : 0 < β)
    (ha : a ∈ Icc (β/128) (π-β/128)) : a ∈ Ioo 0 π :=
  ⟨by linarith only [ha.1,hβ],by linarith only [ha.2,hβ]⟩

private theorem payment (hs : StripEntropy S M) (hf : FlipInvariant S) {a G Y : ℝ} (hβ : 0 < β) (hm : 0 ≤ m)
    (ha : a ∈ Icc (β/128) (π-β/128))
    (hh : Y ≤ G + capDrop S (exp t) m a)
    (hu : armTerm S β t a ≤ fullPay S β b t θ) :
    (exp t)^2 * Y ≤ (exp t)^2 * G + fullPay S β b t θ := by
  refine (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans ?_
  rw [mul_add]
  exact add_le_add_right ((armTerm_covers hs hf hβ hm ha t).trans hu) _

theorem point_pay (hs : StripEntropy S M) (hf : FlipInvariant S) (he : ExteriorDecay S) (hβ : β ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc 0 (β/4))
    (hθ : θ ∈ Ioo (-π) π) (hm : 0 ≤ m) (t : ℝ) :
    let r := exp t
    let P := back m (tilt b) r
    let R := outgoing m (tilt b) (3*β/8) (skew β) r
    r^2 * (Sector.core (β/4) b).indicator (fun φ => armGain S P R
      (capPoint r 0 φ)) θ ≤
      r^2 * fourPrice S P R (capPoint r 0 θ) + fullPay S β b t θ := by
  intro r P R
  obtain ⟨_,h₁,h₂,h₃,h₄⟩ := fullPay_parts hs hβ.1 b t θ
  have hr : 0 < r := exp_pos _
  have hw : R ⊆ front m (3*β/8) r := fun _ hz => hz.1.2
  have hl : R ⊆ front m (-skew β) r := fun _ hz => hz.2
  by_cases hu : θ ∈ Sector.core (β/4) b
  · have hx : 3*β/8 - θ ∈ Icc (β/128) (π-β/128) := by
      have hθ' := Sector.core_subset hb.1 hu
      constructor <;> linarith only [hθ'.1,hθ'.2,hβ.1,hβ.2,pi_gt_three]
    have hy : θ - tilt b ∈ Ioo 0 π :=
      ⟨(Sector.core_shift (by linarith only [hβ.2]) hb.1 hu).1.1,
        ((Sector.core_shift (by linarith only [hβ.2]) hb.1 hu).1.2.trans_lt hθ.2)⟩
    rw [indicator_of_mem hu]
    exact payment hs hf hβ.1 hm hx
      (pay_front hs hf he hr hm (angle_open hβ.1 hx) hw (.inr ⟨rfl,hy⟩)) h₂
  rw [indicator_of_notMem hu]
  rcases angle_regions hβ hb hθ with hx|hx|hx|hx
  · exact payment hs hf hβ.1 hm hx (pay_back hs he hr hm (angle_open hβ.1 hx) _ _) h₁
  · exact payment hs hf hβ.1 hm hx
      (pay_front hs hf he hr hm (angle_open hβ.1 hx) hw (.inl le_rfl)) h₂
  · exact payment hs hf hβ.1 hm hx
      (pay_front hs hf he hr hm (angle_open hβ.1 hx) hl (.inl le_rfl)) h₃
  · have hq : -skew β - (θ-2*π) = 2*π-skew β-θ := by ring
    have hy := pay_front hs hf he hr hm
      (angle_open hβ.1 (show -skew β - (θ-2*π) ∈ Icc (β/128) (π-β/128) by rwa [hq]))
      hl (.inl (le_refl 0))
    rw [cap_cycle,hq] at hy
    exact payment hs hf hβ.1 hm hx hy h₄



theorem angle_bound (hs : StripEntropy S M) (hf : FlipInvariant S) (he : ExteriorDecay S) (hβ : β ∈ Ioc (0:ℝ) (1/1000000)) (hb : b ∈ Ioc 0 (β/4)) (t : ℝ) :
    let r := exp t
    let m := 8*reach b
    let P := back m (tilt b) r
    let R := outgoing m (tilt b) (3*β/8) (skew β) r
    r^2 * (∫ θ in Sector.core (β/4) b,
      rootCost S P (capPoint r 0 θ) -
      rootCost S (P ∪ R) (capPoint r 0 θ)) ≤
    r^2 * (∫ θ in Ioo (-π) π, fourPrice S P R (capPoint r 0 θ)) +
      8/β * farLog S (1/128) β t := by
  intro r m P R
  have hp : Window P := window_back _ _ _
  have hq : Window R := window_outgoing _ _ _ _ _
  have hm : 0 ≤ m := mul_nonneg (by norm_num) (rpow_nonneg hb.1.le _)
  have hβ' : β ∈ Ioc (0:ℝ) 1 := ⟨hβ.1,by linarith only [hβ.2]⟩
  have hsub : Sector.core (β/4) b ⊆ Ioo (-π) π := by
    intro θ hθ
    have hx := Sector.core_subset hb.1 hθ
    exact ⟨(neg_lt_zero.mpr pi_pos).trans hx.1,by linarith only [hx.2,hβ.2,pi_gt_three]⟩
  have hi := armGain_integrable hs.site hp hq r
  have hj := (four_integrable hs.site hp hq r).const_mul (r^2)
  obtain ⟨hk,hv⟩ := fullPay_mass hs hβ.1 b t
  have hl := (Integrable.indicator hi (show MeasurableSet (Sector.core (β/4) b) from measurableSet_Ioc)).const_mul (r^2)
  have hu := integral_mono_ae hl (Integrable.add hj hk.integrableOn)
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ hθ => point_pay hs hf he hβ' hb hθ hm t)
  simp only [Pi.add_apply] at hu
  rw [integral_add hj hk.integrableOn,integral_const_mul,integral_const_mul,
    setIntegral_indicator (show MeasurableSet (Sector.core (β/4) b) from measurableSet_Ioc),
    inter_eq_right.mpr hsub] at hu
  have ht := setIntegral_le_integral (s := Ioo (-π) π) hk
    (.of_forall fun θ => (fullPay_parts hs hβ.1 b t θ).1)
  exact hu.trans (add_le_add_right (ht.trans_eq hv) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side.Sector
end
