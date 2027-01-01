module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Constant

/-! The new right inverse is local and keeps the old composite bound, even for nonconstant inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local

open Acceleration Acceleration.Bundle
open Letter.Period.Magnetic.Packing (Grid)
open scoped ENNReal

variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {m : ℕ}
    {d : Data (Sheet Site E) (Sheet Site W)}
    {s : W →L[ℝ] E} {q : E →L[ℝ] W} {a : Grid m → E →L[ℝ] E}

variable (h : Rows d q s a)

def Rows.localize (h : Rows d q s a) : Data (Sheet Site E) (Sheet Site W) where
  Q := d.Q
  S := d.S
  A := d.A
  R j := repeatAlong (lattice m).parent (pointInverse d j)
  J := d.J
  project := d.project
  start := d.start
  right j x := by
    refine lp.ext (funext fun y => ?_)
    have hh := congrArg (fun z : Sheet Site W => z y) (d.right j (constantSheet W (x y)))
    simp only [h.read,repeat_apply,id_eq,h.row] at hh ⊢
    exact hh

variable {C b D γ : ℝ} {J : W →L[ℝ] E}

theorem Rows.bounds (hb : d.Bounds C b D γ) : h.localize.Bounds C b D γ := by
  have hc := (norm_nonneg _).trans (hb.lift 0)
  refine ⟨hb.read,hb.insert,?_,fun j =>
    (repeat_bound _ _).trans ((point_bound j).trans (hb.back j)),hb.high⟩
  rintro (_|j)
  · exact hb.lift 0
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x =>
    lp.norm_le_of_forall_le (mul_nonneg hc (norm_nonneg x)) fun y => ?_
  change ‖d.A j (d.S j (repeatAlong (lattice m).parent (pointInverse d j) x)) y‖ ≤ _
  rw [h.row]
  have hx : ‖constantSheet W (x y)‖ ≤ ‖x‖ := by
    refine le_trans ?_ (lp.norm_apply_le_norm ENNReal.top_ne_zero x y)
    simpa using (constantSheet W).le_of_opNorm_le constant_bound (x y)
  exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (d.lift (j+1) (constantSheet W (x y))) y).trans
    ((d.lift (j+1)).le_of_opNorm_le_of_le (hb.lift (j+1)) hx)

theorem Rows.sites (hj : d.J = repeatAlong id J) : OnSites m h.localize :=
  ⟨fun j => ⟨q,h.read j⟩,fun j => ⟨s,h.insert j⟩,⟨J,hj⟩,fun j => ⟨pointInverse d j,rfl⟩⟩

theorem Rows.flat : Sustains h.localize (Bundle.flat Site E) (Bundle.flat Site W) :=
  ⟨h.stable.read,h.stable.insert,h.stable.forward,
    fun j => flat_repeat (lattice m).parent (pointInverse d j),h.stable.menu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local
end
