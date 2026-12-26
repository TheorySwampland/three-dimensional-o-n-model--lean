module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Turn

/-! The pointwise derivative of the tilted circle density and the corresponding Ward identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word


open PhaseDiagram MeasureTheory

variable {V E : Type} [Fintype E] (χ : E → XY.Charge V) (A : E → ℝ)
  {D : V → ℝ} {a : E → ℝ} {p : XY.Charge V} {n : ℝ}

def torque (a : E → ℝ) (θ : V → Circle) : ℝ :=
  ∑ e, A e * a e * XY.im (χ e θ)

theorem continuous_torque (a : E → ℝ) : Continuous (torque χ A a) :=
  continuous_finsetSum _ fun e _ =>
    continuous_const.mul (XY.continuous_im.comp (map_continuous (χ e)))

theorem angle_deriv (hχ : ∀ e, Degree D (χ e) (a e)) (t : ℝ) (θ : V → Circle) :
    HasDerivAt (fun s => XY.angleWeight χ A 1 (turn D s θ))
      (-(torque χ A a (turn D t θ)) * XY.angleWeight χ A 1 (turn D t θ)) t := by
  simp only [XY.angleWeight, Pi.one_apply, mul_one]
  have h₁ : HasDerivAt (fun s => ∑ e, A e * XY.re (χ e (turn D s θ)))
      (-(torque χ A a (turn D t θ))) t := by
    rw [torque, ← Finset.sum_neg_distrib]
    refine HasDerivAt.fun_sum fun e _ => ?_
    exact (((hχ e).hasDerivAt_re t θ).const_mul (A e)).congr_deriv (by ring)
  exact h₁.exp.congr_deriv (mul_comm _ _)

variable [Fintype V]

theorem torque_integral (hχ : ∀ e, Degree D (χ e) (a e)) (hp : Degree D p n) :
    n * XY.coefficient χ A p =
      ∫ θ, torque χ A a θ * (XY.im (p θ) * XY.angleWeight χ A 1 θ) ∂XY.product V := by
  let W := XY.angleWeight χ A 1
  let F := fun θ => XY.im (p θ) * W θ
  let G := fun θ => n * (XY.re (p θ) * W θ)
  let K := fun θ => torque χ A a θ * F θ
  have hw : Continuous W := XY.continuous_angleWeight _ _ _
  have hf : Continuous F := (XY.continuous_im.comp (map_continuous p)).mul hw
  have hg : Continuous G := continuous_const.mul
    ((XY.continuous_re.comp (map_continuous p)).mul hw)
  have hk : Continuous K := (continuous_torque χ A a).mul hf
  have h₁ : (∫ θ, G θ - K θ ∂XY.product V) = 0 := by
    apply turn_integral D hf (hg.sub hk)
    intro t θ
    refine ((hp.hasDerivAt_im t θ).mul (angle_deriv χ A hχ t θ)).congr_deriv ?_
    simp only [Pi.sub_apply, K, F, G, W]
    ring
  rw [integral_sub (hg.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hk.integrable_of_hasCompactSupport (.of_compactSpace _)), sub_eq_zero] at h₁
  unfold G at h₁
  rw [integral_const_mul] at h₁
  exact h₁

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
