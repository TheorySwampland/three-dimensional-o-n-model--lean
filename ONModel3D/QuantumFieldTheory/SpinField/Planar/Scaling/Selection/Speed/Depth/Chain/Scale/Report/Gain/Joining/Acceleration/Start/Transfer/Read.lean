module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Connected

/-! A single scalar test at the narrow width supplies all wider normalized readings. Inner branches can always be evaluated at this fixed width. -/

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

theorem mono (F : Frame κ) {a₀ : Wide} (ha : a₀.val ≤ a.val) (v : Flow.Family) :
    price F true a₀ v ≤ price F true a v :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right ha (zero_le_one.trans (expense_nonneg F.ratio.val v.2))))
      (F.diagram.pos v).le

def extend (F : Frame κ) (a₀ : Wide) : Map Words Flow.Family :=
  pull zero_le_one (fun p : Words => price F true a₀ p.2 / price F true p.1 p.2)
    ((price_meas F true measurable_const measurable_snd).div (measurable_price F true))
    Prod.snd measurable_snd

theorem extend_samples {a₀ : Wide} (ha : a₀.val ≤ a.val) (f : Table.Map Flow.Family)
    {V : Flow.Family → ℝ} (hf : ∀ w, Proper F w → price F true a₀ w * f w = amount c w * V w) :
    Samples F a (extend F a₀ f) c V := by
  intro w hw
  have hp := price_pos F true a w
  have ht : |price F true a₀ w / price F true a w| ≤ 1 := by
    rw [abs_of_pos (div_pos (price_pos ..) hp),div_le_iff₀ hp,one_mul]
    exact mono F ha w
  change price F true a w * (trim 1 (price F true a₀ w / price F true a w) * f w) = _
  rw [trim,ite_eq_left ht,← mul_assoc,mul_div_cancel₀ _ hp.ne',hf w hw]

theorem plain_reads {V : Flow.Family → ℝ} {f : Table.Map Flow.Family}
    (hf : ∀ w, Proper F w → price F true a w * f w = amount c w * V w) :
    Reads F u r X true a f c V :=
  fun w hw => hf w ⟨hw.1,hw.2.1⟩

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
