module

public import ONModel3D.StatisticalMechanics.Stiffness.Local.Window
public import ONModel3D.StatisticalMechanics.Stiffness.Local.Update
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Disintegrate
import Mathlib.Tactic.Linarith

/-! The conditional law of the quadrant angles of a finite window given the rest of
the environment, continuity/scalar-variance/field.md, the display before (5).
The spins of the environment outside the window and the components outside the
plane of the axes stay fixed. The angles have the density `angleDensity` with
respect to independent uniform angles. The result is stated as an identity of
integrals with an explicit kernel, for all nonnegative measurable functions of
the environment, so functions of the fixed part may be taken out. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local

open MeasureTheory
open Mark (Axes)
open Color (amplitude cover covered paint)
open scoped Classical InnerProductSpace ENNReal

variable {N : ℕ+} {β s H : ℝ} {E : Axes N} {e : Spin N} {A : Finset Site}
  {ν : ProbabilityMeasure (SpinConfiguration N)} {η : SpinConfiguration N}
  {K : SpinConfiguration N → ℝ≥0∞} {t : ↥A → ℝ}

theorem abs_energy_le (hβ : 0 ≤ β) (hs : 0 ≤ s) {a : Site → ℝ} (ha : ∀ x, 0 ≤ a x)
    (h1 : ∀ x, a x ≤ 1) (A : Finset Site) (ω : Site → Bool) :
    |Frozen.energy A (Frozen.bond β a) (Frozen.site s a) ω| ≤
      (incidentBonds A).card * β + A.card * s := by
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ β fun d _ => ?_).trans_eq
      (nsmul_eq_mul _ _))
    rw [abs_mul, abs_mul, Frozen.sign_abs, Frozen.sign_abs, mul_one, mul_one, Frozen.bond,
      abs_of_nonneg (mul_nonneg hβ (mul_nonneg (ha _) (ha _)))]
    exact mul_le_of_le_one_right hβ ((mul_le_mul (h1 _) (h1 _) (ha _) zero_le_one).trans_eq
      (one_mul 1))
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ s fun x _ => ?_).trans_eq
      (nsmul_eq_mul _ _))
    rw [abs_mul, Frozen.sign_abs, mul_one, Frozen.site, abs_of_nonneg (mul_nonneg hs (ha _))]
    exact mul_le_of_le_one_right hs (h1 _)

/-- The density of the angles is bounded for all environments. -/
theorem exists_density_le (hβ : 0 ≤ β) (hs : 0 ≤ s) (E : Axes N) (v : Option (Finset Site))
    (A : Finset Site) : ∃ C : ℝ, ∀ (η : SpinConfiguration N) (t : ↥A → ℝ),
      angleDensity β s E v η t ≤ C := by
  let c : ℝ := (incidentBonds A).card * β + A.card * s
  have hw (η : SpinConfiguration N) (p : Tables) : |windowEnergy β s E A η p| ≤ 2 * c := by
    refine (abs_add_le _ _).trans ((add_le_add (abs_energy_le hβ hs (amplitude_nonneg _ _)
      (amplitude_le_one E.norm_p η) A _) (abs_energy_le hβ hs (amplitude_nonneg _ _)
        (amplitude_le_one E.norm_q η) A _)).trans_eq ?_)
    ring
  refine ⟨Real.exp (4 * c), fun η t => ?_⟩
  have hp (p : Tables) : Real.exp (shift β s E t η p) ≤ Real.exp (4 * c) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 := (abs_le.mp (hw (place E t η) p)).2
    have h2 := (abs_le.mp (hw η p)).1
    rw [shift]
    linarith
  refine (integral_mono (((reads_shift β s E t η).comp Real.exp).integrable _)
    (integrable_const _) hp).trans_eq ?_
  simp

theorem measurable_angleDensity (hβ : 0 ≤ β) (s : ℝ) (E : Axes N) (v : Option (Finset Site)) :
    Measurable fun x : SpinConfiguration N × (↥A → ℝ) => angleDensity β s E v x.1 x.2 := by
  have h (x : SpinConfiguration N × (↥A → ℝ)) :=
    ((reads_shift β s E x.2 x.1).comp Real.exp).integral_eq (pairLaw β s E v x.1)
  simp only [angleDensity, h, real_values]
  have hE (p : Tables) : Measurable fun η : SpinConfiguration N => windowEnergy β s E A η p := by
    have h1 (u : SpinSpace N) (ω : Site → Bool) : Measurable fun η : SpinConfiguration N =>
        Frozen.energy A (Frozen.bond β (amplitude u η)) (Frozen.site s (amplitude u η)) ω :=
      (Finset.measurable_sum _ fun d _ => (((measurable_amplitude u _).mul
        (measurable_amplitude u _)).const_mul _).mul_const _).add
          (Finset.measurable_sum _ fun x _ => ((measurable_amplitude u x).const_mul _).mul_const _)
    exact (h1 _ _).add (h1 _ _)
  have hp : Measurable fun x : SpinConfiguration N × (↥A → ℝ) => place E x.2 x.1 :=
    ((continuous_place E).comp (continuous_snd.prodMk continuous_fst)).measurable
  refine Finset.measurable_sum _ fun c _ => Measurable.mul ?_ ?_
  · exact (((hE _).comp hp).sub ((hE _).comp measurable_fst)).exp
  · exact ((measurable_single hβ s v E.p (continuous_matching c.1)).mul
      (measurable_single hβ s v E.q (continuous_matching c.2))).comp measurable_fst

/-- The mean of a function of the environment under the conditional law of the
angles of a window. -/
def angleMean (β s : ℝ) (E : Axes N) (A : Finset Site) (K : SpinConfiguration N → ℝ≥0∞)
    (η : SpinConfiguration N) : ℝ≥0∞ :=
  (∫⁻ t, K (place E t η) * ENNReal.ofReal (angleDensity β s E none η t) ∂Mark.angles ↥A) /
    ∫⁻ t, ENNReal.ofReal (angleDensity β s E none η t) ∂Mark.angles ↥A

theorem measurable_section (hβ : 0 ≤ β) (s : ℝ) (E : Axes N) (η : SpinConfiguration N) :
    Measurable fun t : ↥A → ℝ => ENNReal.ofReal (angleDensity β s E none η t) :=
  ((measurable_angleDensity hβ s E none).comp measurable_prodMk_left).ennreal_ofReal

theorem measurable_place (E : Axes N) (η : SpinConfiguration N) :
    Measurable fun t : ↥A → ℝ => place E t η :=
  ((continuous_place E).comp (continuous_id.prodMk continuous_const)).measurable

theorem measurable_angleMean (hβ : 0 ≤ β) (s : ℝ) (E : Axes N) (A : Finset Site)
    (hK : Measurable K) : Measurable (angleMean β s E A K) := by
  have hp : Measurable fun x : SpinConfiguration N × (↥A → ℝ) => place E x.2 x.1 :=
    ((continuous_place E).comp (continuous_snd.prodMk continuous_fst)).measurable
  have hD := (measurable_angleDensity (A := A) hβ s E none).ennreal_ofReal
  exact ((hK.comp hp).mul hD).lintegral_prod_right'.div hD.lintegral_prod_right'

/-- The conditional mean does not read the angles of the window. -/
theorem angleMean_place (hβ : 0 ≤ β) (t : ↥A → ℝ) (η : SpinConfiguration N) (hK : Measurable K) :
    angleMean β s E A K (place E t η) = angleMean β s E A K η := by
  have hD := angleDensity_pos β s E none η t
  have h (r : ↥A → ℝ) : ENNReal.ofReal (angleDensity β s E none (place E t η) r) =
      ENNReal.ofReal (angleDensity β s E none η r) *
        ENNReal.ofReal (angleDensity β s E none η t)⁻¹ := by
    rw [angleDensity_place hβ (by simp) t r, div_eq_mul_inv,
      ENNReal.ofReal_mul (angleDensity_pos β s E none η r).le]
  simp only [angleMean, place_place, h, ← mul_assoc]
  have hm := measurable_section (A := A) hβ s E η
  have hm' : Measurable fun t : ↥A → ℝ => K (place E t η) *
      ENNReal.ofReal (angleDensity β s E none η t) := (hK.comp (measurable_place E η)).mul hm
  rw [lintegral_mul_const _ hm, lintegral_mul_const _ hm']
  exact ENNReal.mul_div_mul_right _ _ (ENNReal.ofReal_pos.mpr (inv_pos.mpr hD)).ne'
    ENNReal.ofReal_ne_top

theorem mass_ne_zero (hβ : 0 ≤ β) (s : ℝ) (E : Axes N) (η : SpinConfiguration N) :
    ∫⁻ t, ENNReal.ofReal (angleDensity β s E none η t) ∂Mark.angles ↥A ≠ 0 := by
  rw [Ne, lintegral_eq_zero_iff (measurable_section hβ s E η)]
  intro h
  obtain ⟨t, ht⟩ := h.exists
  exact (ENNReal.ofReal_pos.mpr (angleDensity_pos β s E none η t)).ne' ht

theorem mass_ne_top (hβ : 0 ≤ β) (hs : 0 ≤ s) (E : Axes N) (η : SpinConfiguration N) :
    ∫⁻ t, ENNReal.ofReal (angleDensity β s E none η t) ∂Mark.angles ↥A ≠ ⊤ := by
  obtain ⟨C, hC⟩ := exists_density_le hβ hs E none A
  refine ((lintegral_mono fun t => ENNReal.ofReal_le_ofReal (hC η t)).trans_lt ?_).ne
  simp

theorem angleMean_mul (hβ : 0 ≤ β) (hs : 0 ≤ s) (hK : Measurable K) (η : SpinConfiguration N) :
    ∫⁻ t, angleMean β s E A K (place E t η) *
      ENNReal.ofReal (angleDensity β s E none η t) ∂Mark.angles ↥A =
        ∫⁻ t, K (place E t η) *
          ENNReal.ofReal (angleDensity β s E none η t) ∂Mark.angles ↥A := by
  simp only [fun t => angleMean_place (s := s) (E := E) hβ t η hK]
  rw [lintegral_const_mul _ (measurable_section hβ s E η), angleMean,
    ENNReal.div_mul_cancel (mass_ne_zero hβ s E η) (mass_ne_top hβ hs E η)]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local
end
