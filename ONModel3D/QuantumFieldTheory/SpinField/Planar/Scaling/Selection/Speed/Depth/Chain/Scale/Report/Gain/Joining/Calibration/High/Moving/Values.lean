module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Unweight.Substitute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Interpret.Gram

/-! At each point of the small real arc, remove the mark factor from
the actual table. All ordinary words and the magnetic normalization
remain unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply

open Critical Network Network.Flow Network.Flow.Slot Filter
open Eliminate (low)
open scoped Classical Topology

variable {Q : FieldLaw 2} {Δ p d u σ : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {η : Wide} (X : Supply κ Q Δ p d u η) (hd : 3 ≤ d)

local notation "W" => Table.Map X.F.Tone

def ordinaryTable (v : W) := unweight (X.one_le hd) (X.F.put X.o η.width v)

def origin (v : W) := X.F.slice (X.ordinaryTable hd v) η.width

theorem ordinary_value (v : W) (w : Family) :
    Network.Flow.value X.F.cost X.F.period_pos (X.F.put X.o η.width v) η.width w =
      X.m.a^count w.2 *
        Network.Flow.value X.F.cost X.F.period_pos (X.ordinaryTable hd v) η.width w := by
  rw [ordinaryTable,value_unweight,inv_pow,mul_inv_cancel_left₀ (pow_ne_zero _ X.m.positive.ne')]

theorem ordinary_print (v : W) (t : Interpret.Stamp X.h X.m.a X.o v) :
    t.b.Printed t.L t.D X.F
      (Network.Flow.value X.F.cost X.F.period_pos (X.ordinaryTable hd v) η.width) := by
  have he : Network.Flow.value X.F.cost X.F.period_pos (X.ordinaryTable hd v) η.width = t.V := by
    funext w
    apply mul_left_cancel₀ (pow_ne_zero (count w.2) X.m.positive.ne')
    rw [← X.ordinary_value hd v w,t.reads]
    rfl
  rw [he]
  exact t.printed

theorem ordinary_factor : ∀ᶠ v in 𝓝 X.base,
    factor (X.ordinaryTable hd v) η (X.origin hd v) = factor X.o η v := by
  filter_upwards [factor_formula X.o η X.valid.paid] with v hv
  have h₀ := (factor_formula (X.ordinaryTable hd v) η X.valid.paid).self_of_nhds
  rw [origin,h₀,hv,X.F.put_slice]
  have he (i : Fin 2) : count (X.F.gaugePair X.F.long i).2 = 0 :=
    Finset.sum_eq_zero fun j _ => Frame.couple_plain _ _ j
  rw [X.ordinary_value hd v (X.F.gaugePair X.F.long 0),
    X.ordinary_value hd v (X.F.gaugePair X.F.long 1),he,he,pow_zero,one_mul,one_mul]

theorem ordinary_gauge : ∀ᶠ v in 𝓝 X.base,
    Gauge (X.ordinaryTable hd v) η (dimension X.o η v) := by
  filter_upwards [X.ordinary_factor hd,X.gauge.power] with v hv he
  refine ⟨?_,hv.trans he.symm⟩
  have hn : couples (X.ordinaryTable hd v) η (X.origin hd v) 1 ≠ 0 := by
    intro hh
    rw [← hv,factor,hh,div_zero] at he
    exact (Real.rpow_pos_of_pos X.F.ratio.property _).ne' he
  have ha (i : Fin 2) : AnalyticAt ℝ
      (fun x => couples (X.ordinaryTable hd v) η x i) (X.origin hd v) :=
    ((Table.eval i).analyticAt _).comp (couples_analytic _ _)
  exact (ha 0).div (ha 1) hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply
end
