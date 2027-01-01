module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Moving.Values
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Magnetic.Tests

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply

open Critical Network Network.Flow Network.Flow.Slot Filter
open Eliminate (low)
open scoped Classical Topology

variable {Q : FieldLaw 2} {Δ p d u σ : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {η : Wide} (X : Supply κ Q Δ p d u η) (hd : 3 ≤ d)


theorem ordinary_level : ∀ᶠ v in 𝓝 X.base, ∀ n,
    atLevel n (table X.m.a X.o η v) =
      X.m.a^n • atLevel n (ladders (X.ordinaryTable hd v) η (X.origin hd v)) := by
  filter_upwards [ladder_entries X.o η X.valid.paid] with v hv n
  have ho := (ladder_entries (X.ordinaryTable hd v) η X.valid.paid).self_of_nhds
  have hc (q : Fin X.F.ends.count × Fin X.F.ends.count) :
      count (X.F.bridge q.1 q.2 n).2 = n-1 := by
    cases n with
    | zero =>
      rw [Frame.bridge_zero,count_join,Frame.topWord,Frame.lowWord,Pattern.count_at,
        Pattern.count_at]
    | succ n => exact X.F.count_bridge _ _ n
  refine matrix_ext fun i j => ?_
  rw [map_smul,smul_eq_mul,origin,ho,atLevel_entry,table,adjust,pullback_apply,id_eq,
    ← atLevel_entry,hv,bridge,bridge,X.F.put_slice]
  rw [← mul_assoc,← mul_assoc,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [X.ordinary_value hd v _,hc]
  cases n with
  | zero => simp
  | succ n => rw [ite_eq_right (Nat.succ_ne_zero _),Nat.succ_sub_one,pow_succ X.m.a n]; ring

variable (h : Gap σ Q Δ d) (ht : Δ+2*σ ≤ 3)
local notation "G" => X.F.ratio.val^(Δ+2*σ)

include h ht in
theorem ordinary_denominator :
    ∀ᶠ v in 𝓝 X.base, denominator X.F (X.discount σ) (table X.m.a X.o η v) =
      denominator X.F (G) (ladders (X.ordinaryTable hd v) η (X.origin hd v)) := by
  filter_upwards [X.ordinary_level hd] with v hv
  have ht₁ := (ContinuousLinearMap.apply ℝ (Transfer κ) (table X.m.a X.o η v)).hasSum
    (term_summable X.F (X.discount_pos σ).le (X.magnetic h.room).small).hasSum
  have ht₂ := (ContinuousLinearMap.apply ℝ (Transfer κ)
    (ladders (X.ordinaryTable hd v) η (X.origin hd v))).hasSum
    (term_summable X.F (X.lower ht).radius.le (X.lower ht).small).hasSum
  rw [denominator,denominator,_root_.sub_apply,_root_.sub_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,hv,pow_zero,one_smul]
  refine congrArg (_ - ·) (ht₁.unique (ht₂.congr_fun fun n => ?_))
  change term X.F (X.discount σ) n (table X.m.a X.o η v) =
    term X.F (G) n (ladders (X.ordinaryTable hd v) η (X.origin hd v))
  rw [term,term,_root_.smul_apply,_root_.smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,hv,map_smul,smul_smul,← X.restore σ,Slot.discount,Slot.discount,
    mul_pow]
  congr 1
  ring

include h ht in
theorem ordinary_window (s : Spectrum Q Δ) :
    ∀ᶠ v in 𝓝 X.base, SpectralWindow (X.ordinaryTable hd v) η (dimension X.o η v) (G) := by
  filter_upwards [X.ordinary_gauge hd,X.ordinary_denominator hd h ht,X.near h s,X.gauge.power]
    with v hg he hv hp
  refine ⟨hg,?_,he ▸ hv.unit⟩
  rw [hp]
  have hb := hv.expands
  rw [rate,X.restore,← div_eq_mul_inv] at hb
  have hp' : 0 < factor X.o η v := hp ▸ Real.rpow_pos_of_pos X.F.ratio.property _
  exact (one_lt_div hp').mp hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply
end
