module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Wall.Transfer

/-! # Mass of the two deletion densities evaluated at the same wall -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Wall


open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist

variable {I : Type} [Fintype I] [DecidableEq I]
  {W U V F G : (I → Circle) → ℝ} {A B R S T : Finset I} {C : ℝ}

variable {D : (I → Circle) → ℝ}

private theorem conditional_ratio (hw : Good W) (U : (I → Circle) → ℝ) (T : Finset I)
    (a : I → Circle) :
    conditional T W (fun z => U z / W z) a = pinned T U a / pinned T W a := by
  unfold conditional
  rw [show (fun z => U z / W z * W z) = U from funext fun z =>
    div_mul_cancel₀ _ (hw.pos z).ne']

omit [Fintype I] [DecidableEq I] in
private theorem ratio_cancel (hw : Good W)
    (hd : ∀ z, W z * D z = V z * U z) :
    (fun z => V z / W z * (U z / W z)) = fun z => D z / W z := by
  funext z
  rw [div_mul_div_comm,← hd, mul_div_mul_left _ _ (hw.pos z).ne']

private theorem mass_identity (hw : Good W) (hu : Good U) (hv : Good V)
    (h : Screens W S A B) (hV : DependsOn (fun z => V z / W z) (A : Set I))
    (hU : DependsOn (fun z => U z / W z) (B : Set I))
    (hd : ∀ z, W z * D z = V z * U z) (x : I → Circle) :
    mass W S (marginal S U) (marginal S V) x =
      pinned S D x * ((∫ z, W z ∂XY.product I) /
        ((∫ z, U z ∂XY.product I) * ∫ z, V z ∂XY.product I)) := by
  have hz : ∀ z, W z ≠ 0 := fun z => (hw.pos z).ne'
  have he := h (F := fun z => V z / W z) (G := fun z => U z / W z)
    (hv.cont.div hw.cont hz) (hu.cont.div hw.cont hz) hV hU x

  rw [ratio_cancel hw hd,conditional_ratio hw,conditional_ratio hw,conditional_ratio hw] at he
  have hx := (pinned_pos S hw.cont hw.pos x).ne'
  have hw' := (total_pos hw.cont hw.pos).ne'
  have hu' := (total_pos hu.cont hu.pos).ne'
  have hv' := (total_pos hv.cont hv.pos).ne'
  field_simp at he
  unfold mass marginal
  field_simp
  nlinarith only [he]

/-- The numerator contains both cuts and both observations use the very
same angle configuration. Its cost is controlled by a comparison on
the support of the outer cut alone. -/
theorem integral_mass_le (hw : Good W) (hu : Good U) (hv : Good V) (hd : Good D)
    (h : Screens W S A B) (hV : DependsOn (fun z => V z / W z) (A : Set I))
    (hU : DependsOn (fun z => U z / W z) (B : Set I))
    (he : ∀ z, W z * D z = V z * U z)
    (hR : DependsOn (fun z => W z / U z) (R : Set I))
    (hc : ∀ z, marginal R U z ≤ C * marginal R D z) :
    (∫ x, mass W S (marginal S U) (marginal S V) x ∂XY.product I) ≤ C := by
  let F := fun z => W z / U z
  have hf : Continuous F := hw.cont.div hu.cont (fun z => (hu.pos z).ne')
  have hp (z) : 0 ≤ F z := (div_pos (hw.pos z) (hu.pos z)).le
  have hh := compare_integrals (m := XY.product I) (hu.record R).cont
    (hd.record R).cont hf hp hc
  rw [integral_marginal hu.cont hf (fun _ _ e => hR e),
    integral_marginal hd.cont hf (fun _ _ e => hR e)] at hh

  have hm : (fun z => F z * U z) = W :=
    funext fun z => div_mul_cancel₀ _ (hu.pos z).ne'
  have hn : (fun z => F z * D z) = V := by
    funext z
    rw [show F z = W z / U z from rfl,div_mul_eq_mul_div,he, mul_div_cancel_right₀ _ (hu.pos z).ne']
  rw [Twist.average,Twist.average,hm,hn] at hh
  simp only [mass_identity hw hu hv h hV hU he,integral_mul_const,integral_pinned_one _ hd.cont]
  have hu' := total_pos hu.cont hu.pos
  have hv' := total_pos hv.cont hv.pos
  have hd' := total_pos hd.cont hd.pos
  field_simp at hh ⊢
  nlinarith only [hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Wall
end
