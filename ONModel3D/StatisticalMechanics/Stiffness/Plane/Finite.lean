module

public import ONModel3D.StatisticalMechanics.Stiffness.Plane.Turn

/-! The absolute correlations of one current with all currents through the
mirror have total size at most the two-point function between one end of
the current and the reflection of the other. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.PlaneSum

open MeasureTheory PhaseDiagram XY
open QuantumFieldTheory.SpinField.NonGaussian.Bridge (Graph)
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Position

variable {I E : Type} [Fintype I] [Fintype E] {F : Fold I} {u v : I} {g : Graph I E}

omit [Fintype I] in
theorem continuous_boltzmann (g : Graph I E) : Continuous (angleWeight g.charge g.coupling 1) :=
  continuous_angleWeight _ _ _

/-- The energy is even, so a test may be composed with the mirror. -/
theorem integral_mirror (hg : F.Compatible g) {f : (I → Circle) → ℝ} (hf : Continuous f) :
    (∫ z, f (z ∘ F.mirror) * angleWeight g.charge g.coupling 1 z ∂product I) =
      ∫ z, f z * angleWeight g.charge g.coupling 1 z ∂product I := by
  refine Eq.trans ?_ (F.integral_flip (f := fun z => f z * angleWeight g.charge g.coupling 1 z)
    (hf.mul (continuous_boltzmann g)))
  simp only [Fold.angleWeight_eq, hg.energy_eq]

theorem sum_flux_mixed (hg : F.Compatible g) (hf : ∀ x, F.level x ≠ 0)
    (hu : F.level u ≤ 0) (hv : F.level v ≤ 0) :
    ∑ e, g.coupling e * (∫ z, flux F g e z * mixed F u v z *
      angleWeight g.charge g.coupling 1 z ∂product I) =
    (∫ z, cosine u (F.mirror v) z * angleWeight g.charge g.coupling 1 z ∂product I) / 2 := by
  let W := angleWeight g.charge g.coupling 1
  have hi (x y : I) : Integrable (fun z => cosine x y z * W z) (product I) :=
    integrable_product ((continuous_cosine x y).mul (continuous_boltzmann g))
  have hs : (∫ z, cosine v (F.mirror u) z * W z ∂product I) =
      ∫ z, cosine (F.mirror v) u z * W z ∂product I := by
    rw [← integral_mirror hg (continuous_cosine _ _)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [cosine, Function.comp_apply, F.involutive u]
    rfl
  have h := integral_flux g hf hu hv
  have he (z : I → Circle) : (cosine v (F.mirror u) z + cosine (F.mirror v) u z) / 2 * W z =
      (cosine v (F.mirror u) z * W z + cosine (F.mirror v) u z * W z) / 2 := by ring
  change _ = ∫ z, (cosine v (F.mirror u) z + cosine (F.mirror v) u z) / 2 * W z ∂product I at h
  simp only [he] at h
  rw [integral_div, integral_add (hi _ _) (hi _ _), hs, add_self_div_two] at h
  simp only [cosine_swap u (F.mirror v)] at h
  exact eq_div_of_mul_eq two_ne_zero ((mul_comm _ _).trans h)

theorem abs_flux_le (hg : F.Compatible g) (hf : ∀ x, F.level x ≠ 0)
    (hu : F.level u ≤ 0) (hv : F.level v ≤ 0) (e : E) :
    |∫ z, flux F g e z * slip v u z * angleWeight g.charge g.coupling 1 z ∂product I| ≤
      (∫ z, flux F g e z * mixed F u v z * angleWeight g.charge g.coupling 1 z ∂product I) +
        ∫ z, flux F g e z * mixed F v u z * angleWeight g.charge g.coupling 1 z ∂product I := by
  let W := angleWeight g.charge g.coupling 1
  have h1 := flux_mixed_nonneg hg hf hu hv e
  have h2 := flux_mixed_nonneg hg hf hv hu e
  by_cases hs : F.commonSide (g.left e) (g.right e)
  · simp only [flux_zero hf hs, zero_mul, integral_zero, abs_zero, add_zero, le_refl]
  have he := (hg.edge e).resolve_left hs
  have hj (x y : I) : Integrable (fun z => flux F g e z * mixed F x y z * W z) (product I) :=
    integrable_product (((continuous_flux F g e).mul (continuous_mixed F x y)).mul
      (continuous_boltzmann g))
  have hc : Continuous fun z => flux F g e z * slip v u z :=
    (continuous_flux F g e).mul (continuous_slip v u)
  have hm := integral_mirror hg hc
  have ht : (∫ z, flux F g e z * slip v u z * W z ∂product I) =
      (∫ z, flux F g e z * mixed F u v z * W z ∂product I) -
        ∫ z, flux F g e z * mixed F v u z * W z ∂product I := by
    have h : (∫ z, flux F g e z * slip v u z * W z ∂product I) +
        ∫ z, flux F g e (z ∘ F.mirror) * slip v u (z ∘ F.mirror) * W z ∂product I =
        ∫ z, 2 * (flux F g e z * mixed F u v z * W z -
          flux F g e z * mixed F v u z * W z) ∂product I := by
      refine (integral_add (integrable_product (hc.mul (continuous_boltzmann g)))
        (integrable_product ((hc.comp (continuous_pi fun i =>
          continuous_apply (F.mirror i))).mul (continuous_boltzmann g)))).symm.trans
        (integral_congr_ae (ae_of_all _ fun z => ?_))
      change flux F g e z * slip v u z * W z +
        flux F g e (z ∘ F.mirror) * slip v u (z ∘ F.mirror) * W z = _
      rw [flux_mirror he]
      linear_combination (-(2 * flux F g e z * W z)) * mixed_sub F u v z
    rw [integral_const_mul, integral_sub (hj u v) (hj v u)] at h
    linarith only [h, hm]
  change |∫ z, flux F g e z * slip v u z * W z ∂product I| ≤ _
  rw [ht]
  exact abs_sub_le_iff.mpr ⟨by dsimp only [W]; linarith only [h1, h2],
    by dsimp only [W]; linarith only [h1, h2]⟩

/-- The plane inequality on a finite folded graph. -/
theorem sum_abs_le (hg : F.Compatible g) (hf : ∀ x, F.level x ≠ 0)
    (hu : F.level u ≤ 0) (hv : F.level v ≤ 0) :
    ∑ e, g.coupling e * |angleAverage g.charge g.coupling 1
      (fun z => flux F g e z * slip v u z)| ≤
    angleAverage g.charge g.coupling 1 (cosine u (F.mirror v)) := by
  have hp := XY.partition_pos g.charge g.coupling 1
  have hs := sum_flux_mixed hg hf hv hu
  rw [← integral_mirror hg (continuous_cosine v (F.mirror u))] at hs
  have hc (z : I → Circle) : cosine v (F.mirror u) (z ∘ F.mirror) = cosine u (F.mirror v) z := by
    rw [← cosine_swap]
    simp only [cosine, Function.comp_apply, F.involutive u]
  simp only [hc] at hs
  simp only [angleAverage, abs_div, abs_of_pos hp, ← mul_div_assoc, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ hp.le
  refine (Finset.sum_le_sum fun e _ =>
    mul_le_mul_of_nonneg_left (abs_flux_le hg hf hu hv e) (g.nonneg e)).trans_eq ?_
  simp only [mul_add, Finset.sum_add_distrib]
  rw [sum_flux_mixed hg hf hu hv, hs, add_halves]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.PlaneSum
end
