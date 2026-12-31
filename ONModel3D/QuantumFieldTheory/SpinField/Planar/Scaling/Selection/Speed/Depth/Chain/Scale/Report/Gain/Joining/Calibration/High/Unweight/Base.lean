module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Magnetic.Width

/-! Remove compensation from the reference sheet. The map is bounded
in this direction even on arbitrarily long marked chains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High

open Critical Network Network.Flow Network.Flow.Slot
open Eliminate (low)
open Equator.Rigid (normalizedKernel)

variable {κ : Type} {A B b a : ℝ}

def unweight (ha : 1 ≤ a) : Sheet A B b →L[ℝ] Sheet A B b :=
  pullback id measurable_id (fun q => (a⁻¹)^count q.2.val.2)
    ((measurable_marks a⁻¹).comp (measurable_subtypeVal.comp measurable_snd)) zero_le_one
    (fun _ => by
      have hp := (one_pos.trans_le ha).le
      rw [abs_of_nonneg (by positivity)]
      exact pow_le_one₀ (inv_nonneg.mpr hp) (inv_le_one_of_one_le₀ ha))

theorem out_unweight (ha : 1 ≤ a) (o : Sheet A B b) (v : Width) (w : Family) :
    out (unweight ha o) (v,w) = (a⁻¹)^count w.2 * out o (v,w) := by
  by_cases h : ∃ z : Width × Index A B b, Prod.map id Subtype.val z = (v,w)
  · obtain ⟨⟨v',z⟩,hz⟩ := h
    have he : w = z.val := (congrArg Prod.snd hz).symm
    subst w
    rw [out_apply,out_apply]
    rfl
  rw [out,out,Function.extend_apply' _ _ _ h,Function.extend_apply' _ _ _ h]
  exact (mul_zero _).symm

theorem value_unweight (ha : 1 ≤ a) (hb : 0 < b) (o : Sheet A B b) (v : Width)
    (C : ℝ) (w : Family) :
    value C hb (unweight ha o) v w = (a⁻¹)^count w.2 * value C hb o v w := by
  unfold value
  split_ifs with hw
  · have : IsEmpty (Fin w.1) := by rw [hw]; exact Fin.isEmpty'
    rw [count,Finset.sum_of_isEmpty,pow_zero,one_mul]
  rw [out_unweight,shrink,count_scale,mul_left_comm]

namespace Supply

variable {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {η : Wide} (X : Supply κ Q Δ p d u η)

theorem one_le (hd : 3 ≤ d) : 1 ≤ X.m.a := by
  have hb := one_pos.trans X.large
  apply le_of_mul_le_mul_right _ (pow_pos hb 3)
  rw [one_mul,X.radius,← Real.rpow_ofNat]
  exact Real.rpow_le_rpow_of_exponent_le X.large.le hd

def plain (hd : 3 ≤ d) := unweight (X.one_le hd) X.o

theorem ordinary_sheet (hd : 3 ≤ d) : Steady X.F.cost X.F.period_pos (X.plain hd)
    (Flow.reference (normalizedKernel Q) Δ X.k X.F.protect X.F.ratio.val) := by
  intro v
  funext w
  rw [plain,value_unweight,X.stable v,weight,← mul_assoc,← mul_pow,
    inv_mul_cancel₀ X.m.positive.ne',one_pow,one_mul]

theorem compare (hd : 3 ≤ d) (w : Family) :
    value X.F.cost X.F.period_pos X.o η.width w =
      X.m.a^count w.2 * value X.F.cost X.F.period_pos (X.plain hd) η.width w := by
  rw [X.stable η,X.ordinary_sheet hd η]
  rfl

theorem unmarked (hd : 3 ≤ d) (w : Family) (hw : Plain w) :
    value X.F.cost X.F.period_pos X.o η.width w =
      value X.F.cost X.F.period_pos (X.plain hd) η.width w := by
  have he : count w.2 = 0 := Finset.sum_eq_zero fun i _ => hw i
  rw [X.compare hd w,he,pow_zero,one_mul]

end Supply
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High
end
