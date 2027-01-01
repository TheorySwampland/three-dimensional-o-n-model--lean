module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.Depth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Mass

/-! The increase of the mark count of the contact word is exactly the summation depth. This absorbs the compensated length factor at no extra geometric cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Transfer

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology

variable {P Q R : Type} [MeasurableSpace P] [MeasurableSpace Q] [MeasurableSpace R]

open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

namespace Shell

open Start.Contact (entry leg Setup)
open scoped ENNReal

def ratio (F : Frame κ) (T : Tuning κ) (c : ℝ) (p : Level) :=
  F.puff p.2 * (c⁻¹)^p.2 * price F false p.1.1 (word F T p) / price F false p.1.1 p.1.2.2

theorem ratio_meas (F : Frame κ) (T : Tuning κ) (c : ℝ) :
    Measurable (ratio F T c) :=
  ((F.measurable_puff.mul ((measurable_from_nat (f := fun n : ℕ => (c⁻¹)^n)).comp
    measurable_snd)).mul (price_meas F false (measurable_fst.comp measurable_fst)
      (measurable_word F T))).div (price_meas F false (measurable_fst.comp measurable_fst)
        ((measurable_snd.comp measurable_snd).comp measurable_fst))

theorem puff_le (hf : Fit F) (hc : 1 ≤ c) (n : ℕ) :
    |F.puff n * (c⁻¹)^n| ≤ 1 * (F.ratio.val^3)^n := by
  have hr := (of_fit hf).large
  have hb : 2 ≤ F.ratio.val := by nlinarith only [hf.protect,hf.ratio]
  have hp : 0 < F.ratio.val := F.ratio.property
  have hv := one_pos.trans_le hc
  rw [Frame.puff,abs_of_pos (by positivity),one_mul,← mul_pow,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  exact (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hc)).trans
    ((mul_le_mul_of_nonneg_right hb hp.le).trans (by
      rw [← sq]
      exact pow_le_pow_right₀ hr.le (by norm_num)))

variable {p : Root}

theorem marks (hs : Setup F T u) (hw : Carrier F u r X p.2.2)
    (hm : IsPoint p.2.2 p.2.1) (n : ℕ) :
    count (word F T (p,n)).2 = count p.2.2.2 + n := by
  let w : Fiber F u r X := ⟨p.2.2,hw⟩
  let b : Start.Contact.End F := .inl (root p).2.2
  have ht := hs.depth b n w hm
  rw [Local.Row.depth,Local.Row.depth,(hs.support b n w hm hw).2.1] at ht
  exact ht

theorem ratio_le (hs : Setup F T u) (hc : 1 ≤ c) (hw : Carrier F u r X p.2.2)
    (hm : IsPoint p.2.2 p.2.1) (n : ℕ) :
    |ratio F T c (p,n)| ≤ Start.Contact.cost F (Start.Contact.width F)
      (Start.Contact.allowance F T) := by
  let w : Fiber F u r X := ⟨p.2.2,hw⟩
  let b : Start.Contact.End F := .inl (root p).2.2
  have ht := hs.change_price b n w hm p.1 (puff_le hs.fit hc n) zero_le_one
  rw [(hs.support b n w hm hw).2.1,one_mul] at ht
  rw [ratio,abs_div,abs_mul,abs_of_pos (price_pos ..),abs_of_pos (price_pos ..),
    div_le_iff₀ (price_pos ..)]
  exact ht.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
    (Start.Contact.cost_pos ..).le (pow_le_one₀ (by norm_num) (by norm_num)))
      (Slot.price_pos ..).le)

end Shell

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
