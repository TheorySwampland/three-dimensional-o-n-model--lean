module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Double

/-! The ordinary weight of the third colour gives back the integral over the spins.
The hyperbolic cosine on the loops of the third colour rotates the plane of the
second and the third component -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator


open scoped ENNReal
open MeasureTheory PhaseDiagram LeeYang FixedCenter.Large FixedCenter.Large.Plane
open LayerBridge.Capacity (exchange)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+} {a b c : Fin N}
  {u v : E → I} {J₀ J J₁ : E → ℝ} {h h₁ : I → ℝ} {t α : E → ℝ}

omit [Fintype I] [Fintype E] [DecidableEq I] in
theorem dart_zero (A : E ⊕ I → ℝ) : dart A 0 = share fun k => ENNReal.ofReal (A k) := by
  funext d
  simp [dart, orient]

omit [Fintype E] in
theorem axisPart_eq (σ : I → Spin N) :
    axisPart c u v (Sum.elim J h) σ = gas u v (plain u v J h) (axial (component c σ)) := by
  unfold axisPart gas plain ringWeight
  rw [dart_zero]
  rfl

omit [Fintype I] [Fintype E] [DecidableEq I] in
theorem rest_flip (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {k : Fin N} (hk : k = a ∨ k = b ∨ k = c)
    [Fintype E] (ε : I → ℤˣ) (σ : I → Spin N) :
    rest a b c u v J (FixedCenter.Large.Sign.flip k ε σ) = rest a b c u v J σ :=
  rest_congr hab hac hbc fun i j ha hb hc => FixedCenter.Large.Sign.flip_other ε σ i (by
    rcases hk with rfl | rfl | rfl <;> assumption)

omit [Fintype I] [Fintype E] [DecidableEq I] in
theorem radius_flip (hab : a ≠ b) (k : Fin N) (ε : I → ℤˣ) (σ : I → Spin N) (i : I) :
    radius a b (FixedCenter.Large.Sign.flip k ε σ i) = radius a b (σ i) := by
  have hs (j : Fin N) : ((FixedCenter.Large.Sign.flip k ε σ i).val j) ^ 2 = ((σ i).val j) ^ 2 := by
    by_cases hj : j = k
    · subst hj
      rw [FixedCenter.Large.Sign.flip_hidden, mul_pow, FixedCenter.Large.Sign.unit_sq, one_mul]
    · rw [FixedCenter.Large.Sign.flip_other _ _ _ hj]
  refine (sq_eq_sq₀ (radius_nonneg _) (radius_nonneg _)).mp ?_
  rw [radius_sq hab, radius_sq hab, hs, hs]

omit [DecidableEq I] in
theorem planePart_congr {σ τ : I → Spin N} (hr : ∀ i, radius a b (σ i) = radius a b (τ i)) :
    planePart a b u v J h t σ = planePart a b u v J h t τ := by
  have hc : coupling a b u v J h σ = coupling a b u v J h τ := by
    funext k
    cases k <;> simp [coupling, hr]
  rw [planePart, planePart, hc]

/-- The ordinary weight of the third colour. -/
theorem colour_plain (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hJ₁ : ∀ e, 0 ≤ J₁ e)
    (hh₁ : ∀ i, 0 ≤ h₁ i) :
    colour a b c u v J₀ J h t (plain u v J₁ h₁) =
      ∫⁻ σ, ENNReal.ofReal (Real.exp (rest a b c u v J₀ σ + axisEnergy c u v J₁ σ)) *
        planePart a b u v J h t σ ∂prior I N := by
  have hA (k : E ⊕ I) : 0 ≤ (Sum.elim J₁ h₁ : E ⊕ I → ℝ) k := by
    cases k with
    | inl e => exact hJ₁ e
    | inr i => exact hh₁ i
  let F (σ : I → Spin N) := ENNReal.ofReal (Real.exp (rest a b c u v J₀ σ)) *
    planePart a b u v J h t σ
  have hF : Measurable F := (continuous_rest.rexp).measurable.ennreal_ofReal.mul
    (measurable_planePart t)
  have hb (ε σ) : F (FixedCenter.Large.Sign.flip c ε σ) = F σ := by
    simp only [F, rest_flip hab hac hbc (.inr (.inr rfl)), planePart_congr (radius_flip hab c ε σ)]
  have h1 := lintegral_axis (c := c) (u := u) (v := v) (J := J₁) hA (fun e => rfl) hF hb
  simp only [axisPart_eq] at h1
  refine Eq.trans (lintegral_congr fun σ => ?_) (h1.symm.trans (lintegral_congr fun σ => ?_))
  · simp only [F]
    ring
  · simp only [F]
    rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    ring

/-- The potential of the components outside a plane, with couplings of its own. -/
def excess (a b c : Fin N) (u v : E → I) (J₀ J₁ J : E → ℝ) (σ : I → Spin N) : ℝ :=
  rest a b c u v J₀ σ + axisEnergy c u v J₁ σ - visibleExchange a b u v J σ

theorem colour_spun (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ i, 0 ≤ h i) (hJ₁ : ∀ e, 0 ≤ J₁ e) (hh₁ : ∀ i, 0 ≤ h₁ i) :
    colour a b c u v J₀ J h t (plain u v J₁ h₁) =
      ENNReal.ofReal (spun a b u v J (energy a u v J h (excess a b c u v J₀ J₁ J)) t) := by
  have hU : Visible hab (excess (I := I) a b c u v J₀ J₁ J) := fun σ x => by
    simp only [excess]
    rw [rest_congr hab hac hbc fun i k ha hb _ => place_other hab σ x i k ha hb,
      axisEnergy_congr fun i => place_other hab σ x i c hac.symm hbc.symm]
    simp only [visibleExchange, spinProj_place]
  have hc : Continuous (excess (N := N) (I := I) a b c u v J₀ J₁ J) :=
    (continuous_rest.add (continuous_axisEnergy c u v J₁)).sub continuous_visibleExchange
  rw [spun_eq hab hJ hh hU hc, colour_plain hab hac hbc hJ₁ hh₁]
  refine lintegral_congr fun σ => ?_
  rw [excess, add_sub_cancel]

omit [Fintype I] [DecidableEq I] in
theorem excess_self (hab : a ≠ b) (σ : I → Spin N) : excess a b c u v J J J σ = 0 := by
  rw [excess, visibleExchange_eq (c := c) hab, sub_self]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator
end
