module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice.Arc

/-! A word outside the replaced slice is read from the steady table.
An active nonempty word acquires a factor determined by its geometry,
independent of the table cost and of the tone input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice

open Network Network.Flow
open scoped Classical

variable {κ : Type} {F G : Frame κ} {V W : Flow.Family → ℝ}
    {o : F.Tables} {q : G.Tables} {c : ℝ} {η μ : Wide}

def widthFactor (F : Frame κ) (η μ : Wide) (w : Flow.Family) :=
  if w.1 ≠ 0 ∧ ∃ t : F.Tone, t.val.val = shrink F.ratio.val F.period F.period_pos w
  then Real.exp (-(μ.val-η.val)*expense F.ratio.val w.2)
  else 1

theorem factor_same (hp : G.period = F.period) (hl : G.long = F.long)
    (ha : G.protect = F.protect) :
    widthFactor G = widthFactor F := by
  cases F
  cases G
  dsimp only at hp hl ha
  subst_vars
  rfl

theorem read_width (hv : Steady F.cost F.period_pos o V) (η μ : Wide)
    (x : Table.Map F.Tone) (w : Flow.Family) :
    value F.cost F.period_pos (F.put o η.width x) η.width w =
      widthFactor F η μ w * value F.cost F.period_pos (F.put o μ.width x) μ.width w := by
  by_cases hw : w.1 = 0
  · simp only [value,hw,ite_true,widthFactor,ne_eq,not_true_eq_false,false_and,ite_false,one_mul]
  rw [value,ite_eq_right hw,value,ite_eq_right hw,widthFactor]
  by_cases h : ∃ t : F.Tone, t.val.val = shrink F.ratio.val F.period F.period_pos w
  · rw [ite_eq_left ⟨hw,h⟩]
    obtain ⟨t,ht⟩ := h
    have he : F.size t = expense F.ratio.val w.2 := by
      unfold Frame.size
      rw [ht]
      exact expense_scale _ _
    rw [← ht,out_apply,out_apply,F.put_apply,F.put_apply]
    change load F.ratio.val F.cost η.val w * x t = _ *
      (load F.ratio.val F.cost μ.val w * x t)
    rw [← he,mul_left_comm,← mul_assoc,F.load_shift _ _ t ht]
  rw [ite_eq_right (fun ha => h ha.2),one_mul,F.out_put o _ _ h,F.out_put o _ _ h]
  have h₁ := congrFun (hv η) w
  have h₂ := congrFun (hv μ) w
  rw [value,ite_eq_right hw] at h₁ h₂
  exact h₁.trans h₂.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice
end
