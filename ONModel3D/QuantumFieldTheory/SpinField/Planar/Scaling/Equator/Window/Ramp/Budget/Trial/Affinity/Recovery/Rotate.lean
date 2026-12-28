module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Reversal
import Mathlib.MeasureTheory.Group.Integral

/-! Remove the odd part by reversing the second table, then
rotate each table into its own record coordinates. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Recovery

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Twist

variable {I : Type} [Fintype I] [DecidableEq I] {S T : Finset I}
    {W : (I → Circle) → ℝ} {F : (I → Circle) → (I → Circle) → ℝ}

omit [DecidableEq I] in
theorem rotate (w v : Circle) (F : (I → Circle) → (I → Circle) → ℝ) :
    (∫ a, ∫ b, F a b ∂XY.product I ∂XY.product I) =
      ∫ a, ∫ b, F (spin w a) (spin v b) ∂XY.product I ∂XY.product I := by
  have he := integral_mul_left_eq_self (μ := XY.product I)
    (fun a => ∫ b, F a b ∂XY.product I) (fun _ => w)
  refine he.symm.trans (integral_congr_ae (ae_of_all _ fun a => ?_))
  exact (integral_mul_left_eq_self (μ := XY.product I) (F (spin w a)) (fun _ => v)).symm

theorem even_integral (S T : Finset I) (hw : Continuous W) (hf : Continuous F.uncurry)
    (hn : ∀ a b, F a (-b) = F a b) :
    (∫ a, ∫ b, F a b * joint S T W a b ∂XY.product I ∂XY.product I) =
      ∫ a, ∫ b, F a b * even S T W a b ∂XY.product I ∂XY.product I := by
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  let f (b : I → Circle) := F a b * joint S T W a b
  let c : I → Circle := fun _ => -1
  have hh : Continuous f :=
    (hf.comp (continuous_const.prodMk continuous_id)).mul (continuous_joint S T hw a)
  have h₁ := hh.integrable_of_hasCompactSupport (μ := XY.product I) (.of_compactSpace _)
  have h₂ : Integrable (fun b => f (c*b)) (XY.product I) := (hh.comp (continuous_const (y := c) |>.mul continuous_id)).integrable_of_hasCompactSupport
    (μ := XY.product I) (.of_compactSpace _)
  have he (b : I → Circle) : F a b * even S T W a b = (f b + f (c*b))/2 := by
    have hc : c*b = -b := spin_minus_one _
    unfold f
    rw [even_eq,hc,hn,← mul_add,mul_div_assoc]
  simp only [he]
  rw [integral_div,integral_add h₁ h₂, integral_mul_left_eq_self,← two_mul,
    mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]

variable {E : Type} [Fintype E] (S T : Finset I) (x y : E → I) (J : E → ℝ)
    (w v : Circle)

theorem shifted (hf : Continuous F.uncurry) (hn : ∀ a b, F a (-b) = F a b) :
    let W := graphWeight x y J
    (∫ a, ∫ b, F a b * joint S T W a b ∂XY.product I ∂XY.product I) =
      ∫ a, ∫ b, F (spin w a) (spin v b) * even S T W a (spin (w⁻¹*v) b)
        ∂XY.product I ∂XY.product I := by
  intro W
  refine (even_integral S T (continuous_graphWeight x y J) hf hn).trans
    ((rotate w v _).trans ?_)
  have he (b : I → Circle) : spin v b = spin w (spin (w⁻¹*v) b) := by
    funext i
    rw [spin,spin,spin,← mul_assoc, mul_inv_cancel_left]
  have hu (a b) : even S T W (spin w a) (spin v b) = even S T W a (spin (w⁻¹*v) b) := by
    rw [he]
    exact even_spin S T x y J w a _
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  exact integral_congr_ae (ae_of_all _ fun b => congrArg (F (spin w a) (spin v b) * ·) (hu a b))

theorem separate_shift (F : (I → Circle) → (I → Circle) → ℝ) :
    let W := graphWeight x y J
    (∫ a, ∫ b, F a b * (pinned S W a * pinned T W b) ∂XY.product I ∂XY.product I) =
      ∫ a, ∫ b, F (spin w a) (spin v b) * (pinned S W a * pinned T W b)
        ∂XY.product I ∂XY.product I := by
  intro W
  refine (rotate w v _).trans ?_
  simp only [W,pinned_spin]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Recovery
