module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Chart

/-! Extend every physical scalar on the strong sheet with its actual per-occurrence discount. The disk and the coefficient outside the load are uniform in the word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension

open Filter Metric Finset
open scoped Classical Topology

variable {r s : ℝ} {z : ℂ} {x : ℝ}

open Network Network.Flow

variable {κ : Type} {F : Frame κ} {o : F.Tables} {Y : ℝ → Table.Map F.Tone}

def probe (F : Frame κ) (q : Width × Flow.Family) : F.Tables →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun T => out T q
      map_add' := fun S T => out_add S T q
      map_smul' := fun a T => out_smul a T q }
    1 (fun T => by rw [one_mul]; exact out_bound T q)

theorem probe_le (F : Frame κ) (q : Width × Flow.Family) : ‖probe F q‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => by
    rw [one_mul]
    exact out_bound T q

theorem strong (t : Grade.Gain F o) (η : Wide) (h : AnalyticAt ℝ Y 0) :
    ∃ r > (0:ℝ), ∃ C ≥ (1:ℝ), C = ‖F.put t.sheet η.width (Y 0)‖ + 1 ∧
      ∀ w : Flow.Family, ∃ q : Curve r,
      (∀ x : ℝ, |x| < r → read x q = t.actual η (Y x) w) ∧
      ∀ z ∈ domain r, t.a^Grade.total w * ‖point z q‖ ≤ C * load F.ratio.val F.cost η.val w := by
  obtain ⟨r,hr,C,hC,heC,he⟩ := readings ((Slot.put_analytic (F := F) t.sheet η _).comp h)
  refine ⟨r,hr,C,hC,heC,fun w => ?_⟩
  let i := (η.width,shrink F.ratio.val F.period F.period_pos w)
  let d := load F.ratio.val F.cost η.val w
  obtain ⟨q,hq,hb⟩ := he (probe F i)
  let a := algebraMap ℝ (Curve r)
  refine ⟨a (t.a⁻¹^Grade.total w) * (if w.1 = 0 then 1 else a d * q),fun x hx => ?_,fun z hz => ?_⟩
  · rw [Grade.Gain.actual,← t.down_put,Grade.value_discount,Grade.boost,Flow.value]
    simp only [a,map_mul,AlgHom.commutes,apply_ite (read x),map_one,hq x hx]
    rfl
  have hp := pow_pos (zero_lt_one.trans_le t.one) (Grade.total w)
  have ha (x : ℝ) : algebraMap ℝ ℂ x = (x:ℂ) := rfl
  dsimp only [a]
  rw [map_mul,AlgHom.commutes,norm_mul,ha,Complex.norm_real,Real.norm_eq_abs,
    inv_pow,abs_of_pos (inv_pos.mpr hp),mul_inv_cancel_left₀ hp.ne']
  by_cases hw : w.1 = 0
  · rw [ite_eq_left hw,map_one,norm_one]
    refine one_le_mul_of_one_le_of_one_le hC ?_
    have hi : IsEmpty (Fin w.1) := by rw [hw]; infer_instance
    have hc : count w.2 = 0 := Finset.sum_of_isEmpty _
    have hf : F.cost^w.1 = 1 := by rw [hw,pow_zero]
    rw [load,hc,hf,pow_zero,mul_one,one_mul]
    exact Real.one_le_exp (mul_nonneg η.nonneg (zero_le_one.trans (expense_nonneg _ _)))
  have hd : 0 < d := load_pos F.ratio.property F.cost_pos _ _
  rw [ite_eq_right hw,map_mul,AlgHom.commutes,norm_mul,ha,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hd,mul_comm]
  exact mul_le_mul_of_nonneg_right ((hb z hz).trans
    (mul_le_of_le_one_left (zero_le_one.trans hC) (probe_le F i))) hd.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension
end
