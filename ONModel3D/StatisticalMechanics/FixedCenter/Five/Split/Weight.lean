module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Split.Integral
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Chain.Mixture

/-! Positivity and continuity of both tilts and the real quadratic field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Split

open MeasureTheory LeeYang PhaseDiagram Finset
open Moderate.Coupling (tableSum tableSum_pos complement integral_complement)
open Moderate.Exchange (tableRatio tableGain one_le_tableRatio continuous_tableRatio)
open scoped unitInterval

variable {V E : Type} [Fintype V] [Fintype E] {d : V → ℝ} {u v : E → V} {J s : E → ℝ}
  {f g : (V → ℝ) → ℝ}

theorem table_cont (u v : E → V) (J : E → ℝ) : Continuous (tableSum u v J) :=
  (Decay.Growth.Chain.continuous_partition (Large.Plane.charge u v)).comp
    (continuous_pi fun i => Moderate.Exchange.continuous_edgeTable i)

theorem base_weight (u v : E → V) (J : E → ℝ) (d : V → ℝ) : Weight d (base u v J d) :=
  ⟨(table_cont u v J).mul ((table_cont u v J).comp (continuous_const.sub continuous_id)),
    fun _ _ => mul_pos (tableSum_pos _) (tableSum_pos _)⟩

theorem plus_weight (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (s : E → ℝ) (d : V → ℝ) :
    Weight d (plus u v J s d) :=
  ⟨(base_weight u v J d).cont.mul (continuous_tableRatio s),
    fun w hw => mul_pos ((base_weight u v J d).pos w hw) (zero_lt_one.trans_le (one_le_tableRatio hJ s _))⟩

omit [Fintype V] in
theorem Weight.flip (h : Weight d f) : Weight d (fun w => f (d-w)) :=
  ⟨h.cont.comp (continuous_const.sub continuous_id),
    fun _ hw => h.pos _ ⟨sub_nonneg.mpr hw.2,sub_le_self _ hw.1⟩⟩

theorem minus_weight (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (s : E → ℝ) (d : V → ℝ) :
    Weight d (minus u v J s d) := (plus_weight u v hJ s d).flip

theorem force_weight (u v : E → V) (J : E → ℝ) (d : V → ℝ) (s : ℝ) :
    Weight d (force u v J d s) :=
  ⟨(base_weight u v J d).cont.mul
    (continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_apply i)).rexp,
    fun w hw => mul_pos ((base_weight u v J d).pos w hw) (Real.exp_pos _)⟩

omit [Fintype V] in
theorem x_flip (d : V → ℝ) (q : V → I) : x d (complement q) = d - x d q := by
  ext i
  change d i * (1-(q i).val) = d i - d i * (q i).val
  ring

theorem mass_flip (d : V → ℝ) (hf : Continuous f) : mass d (fun w => f (d-w)) = mass d f := by
  have he := integral_complement (f := fun q => f (x d q)) (hf.comp (x_cont d))
  simp only [x_flip] at he
  exact he

theorem base_flip (u v : E → V) (J : E → ℝ) (d w : V → ℝ) :
    base u v J d (d - w) = base u v J d w := by rw [base,sub_sub_cancel,base,mul_comm]

theorem mass_minus (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (s : E → ℝ) (d : V → ℝ) :
    mass d (minus u v J s d) = mass d (plus u v J s d) :=
  mass_flip d (plus_weight u v hJ s d).cont

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Split
end
