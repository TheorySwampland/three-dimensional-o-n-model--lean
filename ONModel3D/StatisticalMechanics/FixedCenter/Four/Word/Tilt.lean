module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Local
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Fourth

/-! Basic partition inequalities for the one-time tilt, including negative real fields. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word


open PhaseDiagram MeasureTheory Four.Stream
open scoped ENNReal

variable {N : ℕ+} {V E J : Type} {s L : ℝ} {G : Graph N V E}
  {p : Profile N V E} {X : Finset V} {Y : Finset E} {i : V} {k m : ℕ}
  {q : XY.Charge (Table V E)} {ξ : J → XY.Charge (Table V E)} {b : J → ℝ}

variable [Fintype V] [Fintype E] [Fintype J] (G : Graph N V E)
  (ξ : J → XY.Charge (Table V E)) (b : J → ℝ) (q : XY.Charge (Table V E))

omit [Fintype V] [Fintype E] in
theorem inserted_one (s : ℝ) : inserted G s ξ b 1 = tilt G s ξ b := by
  funext x
  change XY.re 1 * tilt G s ξ b x = _
  simp [XY.re]

omit [Fintype V] [Fintype E] in
theorem tilt_zero (s : ℝ) : tilt G s ξ 0 = fun _ => 1 := by
  funext x
  simp [tilt, XY.angleWeight]

omit [Fintype V] [Fintype E] in
theorem tilt_uniform (s t : ℝ) (x : Snapshot N V E) :
    tilt G s ξ (fun _ => t) x = Real.exp (t * ∑ j, observe G s (ξ j) x) := by
  simp only [tilt, XY.angleWeight, observe, Pi.one_apply, mul_one, Finset.mul_sum]

theorem integral_tilt (hs : 0 < s) :
    (∫ x, tilt G s ξ b x ∂G.snap s) = ∫ p, weight G s ξ b 1 p ∂radial N V E := by
  rw [← inserted_one]
  exact (profile_plain G ξ b 1 hs).2

theorem tilt_mono (hs : 0 < s) (hb : ∀ j, 0 ≤ b j) {c : J → ℝ} (hc : ∀ j, b j ≤ c j) :
    (∫ x, tilt G s ξ b x ∂G.snap s) ≤ ∫ x, tilt G s ξ c x ∂G.snap s := by
  rw [integral_tilt G ξ b hs, integral_tilt G ξ c hs]
  refine integral_mono_ae (profile_plain G ξ b 1 hs).1 (profile_plain G ξ c 1 hs).1 ?_
  filter_upwards [Projection.ae_positive N V E] with p hp
  unfold weight
  apply mul_le_mul_of_nonneg_left _ (Elevate.rho_pos G hs p).le
  apply Large.Lift.coefficient_mono _ (sum_nonneg (rates_nonneg G hs hp) hb)
  rintro (e | j)
  · exact le_rfl
  · exact hc j

theorem one_le_tilt (hs : 0 < s) (hb : ∀ j, 0 ≤ b j) :
    1 ≤ ∫ x, tilt G s ξ b x ∂G.snap s := by
  have h := tilt_mono G ξ 0 hs (fun _ => le_rfl) hb
  rw [tilt_zero, integral_const, probReal_univ, one_smul] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
