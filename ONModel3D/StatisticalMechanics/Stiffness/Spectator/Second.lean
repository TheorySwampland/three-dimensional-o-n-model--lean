module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Physical

/-! Loops of the second and the third component in a field along the first one. The
hyperbolic cosine of the flow on the loops of the third component produces the
rotation of the plane of these two components -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator


open scoped ENNReal
open MeasureTheory PhaseDiagram LeeYang FixedCenter.Large FixedCenter.Large.Plane

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+} {a b c : Fin N}
  {u v : E → I} {J : E → ℝ} {h : I → ℝ} {α : E → ℝ}

theorem planePart_free (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i) (α : E → ℝ) (σ : I → Spin N) :
    planePart b c u v J 0 α σ = gas u v (ringWeight u v (Sum.elim J h) (Sum.elim α 0))
      (radial (disc b c 0 σ)) := by
  have hA (k : E ⊕ I) : 0 ≤ (Sum.elim J h : E ⊕ I → ℝ) k := by
    cases k with
    | inl e => exact hJ e
    | inr i => exact hh i
  have h0 (o : Option I) : 0 ≤ disc b c 0 σ o := by
    cases o with
    | none => exact le_rfl
    | some i => exact radius_nonneg _
  have h1 (o : Option I) : disc b c 0 σ o ≤ 1 := by
    cases o with
    | none => exact zero_le_one
    | some i => exact radius_le_one _
  have hc : coupling b c u v J 0 σ = fun k => (Sum.elim J h : E ⊕ I → ℝ) k *
      (disc b c 0 σ (head u k) * disc b c 0 σ (tail v k)) := by
    funext k
    cases k <;> simp [coupling, disc, head, tail]
  rw [planePart, hc]
  exact angle_loops u v hA _ h0 h1

/-- The energy of the components outside the second plane. -/
def outer (a b c : Fin N) (u v : E → I) (J : E → ℝ) (h : I → ℝ) (σ : I → Spin N) : ℝ :=
  rest a b c u v J σ + axisEnergy a u v J σ + projection h a σ

omit [DecidableEq I] in
theorem continuous_outer : Continuous (outer (N := N) a b c u v J h) :=
  (continuous_rest.add (continuous_axisEnergy a u v J)).add (continuous_projection h a)

omit [DecidableEq I] in
theorem outer_place (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (σ : I → Spin N) (x : I → Circle) :
    outer a b c u v J h (place hbc σ x) = outer a b c u v J h σ := by
  rw [outer, rest_congr hab hac hbc fun i k _ hb hc => place_other hbc σ x i k hb hc,
    axisEnergy_congr fun i => place_other hbc σ x i a hab hac, projection]
  simp only [place_other hbc σ x _ a hab hac]
  rfl

/-- The joint moments of the second and the third component. -/
def outerMoments (a b c : Fin N) (u v : E → I) (J : E → ℝ) (h : I → ℝ) (m : Option I → ℕ) : ℝ≥0∞ :=
  ∫⁻ σ, ENNReal.ofReal (Real.exp (outer a b c u v J h σ)) * radial (disc b c 0 σ) m ∂prior I N

omit [DecidableEq I] in
theorem lintegral_outer (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (k q : Option I → ℕ) :
    ∫⁻ σ, ENNReal.ofReal (Real.exp (outer a b c u v J h σ)) *
      (axial (component b σ) k * axial (component c σ) q) ∂prior I N =
        outerMoments a b c u v J h (k + q) := by
  have hR : Measurable fun σ : I → Spin N => ENNReal.ofReal (Real.exp (outer a b c u v J h σ)) :=
    (continuous_outer.rexp).measurable.ennreal_ofReal
  have h1 := lintegral_pair hbc hR (fun σ x => by rw [outer_place hab hac hbc])
    (fun i => k (some i)) fun i => q (some i)
  by_cases h0 : k none = 0 ∧ q none = 0
  · have ha (p : Fin N) (σ : I → Spin N) {k : Option I → ℕ} (hk : k none = 0) :
        axial (component p σ) k = axisRead p (fun i => k (some i)) σ := by
      simp [axial, axisRead, Fintype.prod_option, component, hk, half]
    have hr (σ : I → Spin N) : radial (disc b c 0 σ) (k + q) =
        discRead b c ((fun i => k (some i)) + fun i => q (some i)) σ := by
      rw [radial, Fintype.prod_option, discRead]
      simp only [Pi.add_apply, h0.1, h0.2]
      rw [add_zero, mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, one_mul]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [ENNReal.ofReal_pow (radius_nonneg _), ← pow_mul]
      rfl
    rw [outerMoments]
    simp only [ha b _ h0.1, ha c _ h0.2, hr]
    exact h1
  · have hz (σ : I → Spin N) : axial (component b σ) k * axial (component c σ) q = 0 := by
      by_cases hk : k none = 0
      · rw [axial_none (c := c) σ fun hq => h0 ⟨hk,hq⟩, mul_zero]
      · rw [axial_none (c := b) σ hk, zero_mul]
    have hr (σ : I → Spin N) : radial (disc b c 0 σ) (k + q) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ none) ?_
      have h2 : k none + q none ≠ 0 := fun h => h0 (Nat.add_eq_zero_iff.mp h)
      simp only [disc, Option.elim, Pi.add_apply, ENNReal.ofReal_zero]
      rw [zero_pow (Nat.mul_ne_zero two_ne_zero h2), zero_mul]
    simp only [outerMoments, hz, hr]

/-- The additional weight on the loops of the third component. -/
def tilt (u v : E → I) (J : E → ℝ) (h : I → ℝ) (α : E → ℝ) (l : Ring I E) : ℝ≥0∞ :=
  ringWeight u v (Sum.elim J h) 0 l * ENNReal.ofReal (Real.cosh (flux α l) - 1)

omit [Fintype I] [Fintype E] [DecidableEq I] in
theorem plain_tilt : plain u v J h + (plain u v J h + tilt u v J h α) =
    evenWeight u v (Sum.elim J h) (Sum.elim α 0) := by
  funext l
  have h1 : ENNReal.ofReal (Real.cosh (flux α l)) = 1 + ENNReal.ofReal (Real.cosh (flux α l) - 1) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
      (sub_nonneg.mpr (Real.one_le_cosh _)), add_sub_cancel]
  have h2 : (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 1 := ENNReal.inv_two_add_inv_two
  change _ = ringWeight u v (Sum.elim J h) 0 l * ENNReal.ofReal (Real.cosh (flux α l))
  simp only [Pi.add_apply, plain, tilt, h1]
  rw [← add_assoc, ← add_mul, h2]
  ring

/-- The rotation of the plane perpendicular to the field. -/
theorem colour_second (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ i, 0 ≤ h i) (α : E → ℝ) :
    colour a b c u v J J h 0 (plain u v J h + tilt u v J h α) =
      ENNReal.ofReal (spun b c u v J (energy a u v J h 0) α) := by
  let ρ := plain u v J h + tilt u v J h α
  let G (σ : I → Spin N) := gas u v ρ (axial (component c σ))
  let R (σ : I → Spin N) := ENNReal.ofReal (Real.exp (outer a b c u v J h σ))
  have hR : Measurable R := (continuous_outer.rexp).measurable.ennreal_ofReal
  have hG : Measurable G := measurable_gas ρ
  have hGc {σ τ : I → Spin N} (hc : ∀ i, (σ i).val c = (τ i).val c) : G σ = G τ := by
    have h1 : component c σ = component c τ := by
      funext o
      cases o with
      | none => rfl
      | some i => exact hc i
    simp only [G, h1]
  have hA (k : E ⊕ I) : 0 ≤ (Sum.elim J h : E ⊕ I → ℝ) k := by
    cases k with
    | inl e => exact hJ e
    | inr i => exact hh i
  let U (σ : I → Spin N) := -axisEnergy c u v J σ
  have hU : Visible hab U := fun σ x => congrArg Neg.neg
    (axisEnergy_congr fun i => place_other hab σ x i c hac.symm hbc.symm)
  have hc : Continuous U := (continuous_axisEnergy c u v J).neg
  -- undo the integral over the angles of the first plane
  have h1 := lintegral_energy (u := u) (v := v) (J := J) (h := h) hab hU hc hG fun σ x =>
    hGc fun i => place_other hab σ x i c hac.symm hbc.symm
  have e1 (σ : I → Spin N) : visibleExchange a b u v J σ + U σ = rest a b c u v J σ := by
    rw [visibleExchange_eq (c := c) hab, add_neg_cancel_right]
  have e2 (σ : I → Spin N) : energy a u v J h U σ = outer a b c u v J h σ + axisEnergy b u v J σ := by
    rw [FixedCenter.Large.Plane.energy, exchange_visible hab, visibleExchange_eq (c := c) hab, outer]
    ring
  simp only [e1, e2] at h1
  have h2 : colour a b c u v J J h 0 ρ =
      ∫⁻ σ, (R σ * G σ) * ENNReal.ofReal (Real.exp (axisEnergy b u v J σ)) ∂prior I N := by
    refine Eq.trans (lintegral_congr fun σ => ?_) (h1.symm.trans (lintegral_congr fun σ => ?_))
    · simp only [G]
      ring
    · simp only [R]
      rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
      ring
  -- expand the second component
  have hb (ε σ) : R (FixedCenter.Large.Sign.flip b ε σ) * G (FixedCenter.Large.Sign.flip b ε σ) =
      R σ * G σ := by
    have h3 : outer a b c u v J h (FixedCenter.Large.Sign.flip b ε σ) = outer a b c u v J h σ := by
      rw [outer, rest_flip hab hac hbc (.inr (.inl rfl)),
        axisEnergy_congr fun i => FixedCenter.Large.Sign.flip_other ε σ i hab, projection]
      simp only [FixedCenter.Large.Sign.flip_other ε σ _ hab]
      rfl
    simp only [R, h3]
    rw [hGc fun i => FixedCenter.Large.Sign.flip_other ε σ i hbc.symm]
  have h3 := lintegral_axis (c := b) (u := u) (v := v) (J := J) hA (fun e => rfl) (hR.mul hG) hb
  simp only [axisPart_eq] at h3
  have h4 : colour a b c u v J J h 0 ρ =
      gas u v (plain u v J h + ρ) (outerMoments a b c u v J h) := by
    rw [h2]
    refine h3.trans (Eq.trans (lintegral_congr fun σ => ?_)
      ((lintegral_two (u := u) (v := v) hR (measurable_axial (c := c)) (measurable_axial (c := b)) ρ (plain u v J h)).trans ?_))
    · simp only [Pi.mul_apply, G]
      ring
    · rw [gas, gas, soup_superpose]
      refine congrArg (fun F => soup (ringVisits u v) (plain u v J h) F 0) (funext fun k => ?_)
      refine congrArg (fun F => soup (ringVisits u v) ρ F 0) (funext fun q => ?_)
      rw [← lintegral_outer hab hac hbc]
      exact lintegral_congr fun σ => by ring
  -- resum in the second plane
  have hU' : Visible hbc (projection (N := N) h a) := fun σ x => by
    simp only [projection, place_other hbc σ x _ a hab hac]
  have h5 := spun_eq (u := u) (v := v) (J := J) (h := 0) hbc hJ (fun _ => le_rfl) hU'
    (continuous_projection h a) α
  have e3 : energy (N := N) b u v J 0 (projection h a) = energy a u v J h 0 := by
    funext σ
    simp [FixedCenter.Large.Plane.energy, projection]
  have e4 (σ : I → Spin N) : visibleExchange b c u v J σ + projection h a σ =
      outer a b c u v J h σ := by
    have h6 := exchange_visible (u := u) (v := v) (J := J) hbc σ
    have h7 := exchange_visible (u := u) (v := v) (J := J) hab σ
    have h8 := visibleExchange_eq (c := c) (u := u) (v := v) (J := J) hab σ
    rw [outer]
    linarith
  rw [e3] at h5
  simp only [e4] at h5
  rw [h5, h4]
  have e5 : gas u v (plain u v J h + ρ) (outerMoments a b c u v J h) =
      gas u v (ringWeight u v (Sum.elim J h) (Sum.elim α 0)) (outerMoments a b c u v J h) := by
    have h6 := gas_even (u := u) (v := v) (Sum.elim J h) (Sum.elim α 0) 0 (outerMoments a b c u v J h)
    rw [add_zero, add_zero] at h6
    rw [h6, plain_tilt]
  rw [e5]
  simp only [planePart_free hJ hh]
  have hm (m : Option I → ℕ) : Measurable fun σ : I → Spin N => R σ * radial (disc b c 0 σ) m :=
    hR.mul (measurable_radial 0 m)
  refine Eq.trans (lintegral_soup hm 0).symm (lintegral_congr fun σ => ?_)
  exact gas_const_mul _ _ _

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator
end
