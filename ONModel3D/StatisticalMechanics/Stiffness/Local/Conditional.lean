module

public import ONModel3D.StatisticalMechanics.Stiffness.Local.Density
public import ONModel3D.StatisticalMechanics.Stiffness.Local.Turn
import Mathlib.Tactic.Linarith

/-! The angles of a finite window of a Gibbs state have the density
`angleDensity` given the rest of the environment, with respect to independent
uniform angles in the first quadrant, continuity/scalar-variance/field.md, the
display before (5). The proof weights the state by the inverse Boltzmann factor
of the window, whose mean over the signs is a function of the environment, and
resamples the window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local

open MeasureTheory
open Mark (Axes)
open Color (amplitude cover covered paint)
open QFTModel.ONModel3D.StatisticalMechanics.ExternalField (IsFieldGibbs)
open scoped Classical InnerProductSpace ENNReal

variable {N : ℕ+} {β s H : ℝ} {E : Axes N} {e : Spin N} {A : Finset Site}
  {ν : ProbabilityMeasure (SpinConfiguration N)} {η : SpinConfiguration N}
  {K : SpinConfiguration N → ℝ≥0∞} {t : ↥A → ℝ}

/-- The mean over the signs of the inverse Boltzmann factor of a window. -/
def balance (β s : ℝ) (E : Axes N) (e : Spin N) (H : ℝ) (A : Finset Site)
    (η : SpinConfiguration N) : ℝ :=
  (∫ p, Real.exp (-windowEnergy β s E A η p) ∂pairLaw β s E none η) *
    Real.exp (-ground β e H E A η)

theorem reads_inverse (β s : ℝ) (E : Axes N) (A : Finset Site) (η : SpinConfiguration N) :
    Reads (neighborhood A) fun p => Real.exp (-windowEnergy β s E A η p) :=
  (reads_windowEnergy β s E A η).comp fun z => Real.exp (-z)

theorem balance_pos (β s : ℝ) (E : Axes N) (e : Spin N) (H : ℝ) (A : Finset Site)
    (η : SpinConfiguration N) : 0 < balance β s E e H A η :=
  mul_pos (integral_exp_pos ((reads_inverse β s E A η).integrable _)) (Real.exp_pos _)

theorem balance_place (hβ : 0 ≤ β) (e : Spin N) (H : ℝ) (t : ↥A → ℝ) (η : SpinConfiguration N) :
    (balance β s E e H A (place E t η))⁻¹ =
      angleDensity β s E none η t * (balance β s E e H A η)⁻¹ := by
  have h := integral_place (s := s) (E := E) (η := η) (t := t) hβ (v := none) (by simp)
    (reads_inverse β s E A (place E t η))
  have h1 (p : Tables) : Real.exp (-windowEnergy β s E A (place E t η) p) *
      Real.exp (shift β s E t η p) = Real.exp (-windowEnergy β s E A η p) := by
    rw [← Real.exp_add, shift]
    congr 1
    ring
  simp only [h1] at h
  rw [balance, h, ground_place, balance, div_mul_eq_mul_div, inv_div, div_eq_mul_inv]

theorem windowEnergy_cover (β s : ℝ) (E : Axes N) (A : Finset Site) (σ : SpinConfiguration N) :
    windowEnergy β s E A (cover E σ) = windowEnergy β s E A σ := by
  funext p
  rw [windowEnergy, Color.amplitude_p_cover, Color.amplitude_q_cover, windowEnergy]

theorem ground_cover (β : ℝ) (e : Spin N) (H : ℝ) (E : Axes N) (A : Finset Site)
    (σ : SpinConfiguration N) : ground β e H E A (cover E σ) = ground β e H E A σ := by
  simp only [ground, cover, Color.base_fold]

theorem balance_cover (β s : ℝ) (E : Axes N) (e : Spin N) (H : ℝ) (A : Finset Site)
    (σ : SpinConfiguration N) : balance β s E e H A (cover E σ) = balance β s E e H A σ := by
  rw [balance, windowEnergy_cover, ground_cover, pairLaw_cover, balance]

theorem measurable_balance (hβ : 0 ≤ β) (s : ℝ) (E : Axes N) (e : Spin N) (H : ℝ)
    (A : Finset Site) : Measurable (balance β s E e H A) := by
  have h1 (p : Tables) : Measurable fun η : SpinConfiguration N => windowEnergy β s E A η p := by
    have h2 (u : SpinSpace N) (ω : Site → Bool) : Measurable fun η : SpinConfiguration N =>
        Frozen.energy A (Frozen.bond β (amplitude u η)) (Frozen.site s (amplitude u η)) ω :=
      (Finset.measurable_sum _ fun d _ => (((measurable_amplitude u _).mul
        (measurable_amplitude u _)).const_mul _).mul_const _).add
          (Finset.measurable_sum _ fun x _ => ((measurable_amplitude u x).const_mul _).mul_const _)
    exact (h2 _ _).add (h2 _ _)
  have hb (x : Site) : Continuous fun η : SpinConfiguration N => E.base (η x).val :=
    E.continuous_base.comp (continuous_subtypeVal.comp (continuous_apply x))
  have hg : Continuous (ground β e H E A) :=
    (continuous_const.mul (continuous_finsetSum _ fun d _ => (hb _).inner (hb _))).add
      (continuous_const.mul (continuous_finsetSum _ fun x _ => continuous_const.inner (hb x)))
  exact (measurable_pair hβ s E none (reads_inverse β s E A) fun p => (h1 p).neg.exp).mul
    hg.neg.rexp.measurable

/-- The weight `exp(-exponent)/balance` has mean one given the environment. -/
theorem lintegral_weight (hβ : 0 ≤ β) (hq : Color.Disintegrates β s E ν)
    (hsp : H * ⟪e.val, E.p⟫_ℝ = s) (hsq : H * ⟪e.val, E.q⟫_ℝ = s) (hK : Measurable K) :
    ∫⁻ σ, K (cover E σ) * ENNReal.ofReal (Real.exp (-exponent β e H A σ) /
      balance β s E e H A (cover E σ)) ∂ν.toMeasure = ∫⁻ σ, K (cover E σ) ∂ν.toMeasure := by
  have hc := (Color.continuous_cover E).measurable
  have he : Measurable fun σ : SpinConfiguration N => Real.exp (-exponent β e H A σ) :=
    (continuous_exponent β e H A).neg.rexp.measurable
  have hm : Measurable fun σ => K (cover E σ) * ENNReal.ofReal (Real.exp (-exponent β e H A σ) /
      balance β s E e H A (cover E σ)) :=
    (hK.comp hc).mul (he.div ((measurable_balance hβ s E e H A).comp hc)).ennreal_ofReal
  rw [Walk.lintegral_quench hβ hq hm]
  refine lintegral_congr fun σ => ?_
  let g (p : Tables) : ℝ := Real.exp (-windowEnergy β s E A σ p) *
    (Real.exp (-ground β e H E A σ) / balance β s E e H A σ)
  have hg : Reads (neighborhood A) g := (reads_inverse β s E A σ).comp (· * _)
  have h1 (p : Tables) : K (cover E (paint E p.1 p.2 (cover E σ))) *
      ENNReal.ofReal (Real.exp (-exponent β e H A (paint E p.1 p.2 (cover E σ))) /
        balance β s E e H A (cover E (paint E p.1 p.2 (cover E σ)))) =
      K (cover E σ) * ENNReal.ofReal (g p) := by
    rw [Color.cover_paint, Color.cover_cover, exponent_paint hsp hsq, balance_cover, neg_add,
      Real.exp_add, mul_div_assoc]
  have h2 : ∫⁻ p, ENNReal.ofReal (g p) ∂pairLaw β s E none σ = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hg.integrable _) (ae_of_all _ fun p =>
      mul_nonneg (Real.exp_pos _).le (div_pos (Real.exp_pos _) (balance_pos _ _ _ _ _ _ _)).le),
      integral_mul_const, ← mul_div_assoc]
    rw [show (∫ p, Real.exp (-windowEnergy β s E A σ p) ∂pairLaw β s E none σ) *
      Real.exp (-ground β e H E A σ) = balance β s E e H A σ from rfl,
      div_self (balance_pos _ _ _ _ _ _ _).ne', ENNReal.ofReal_one]
  have hgm : Measurable fun p => ENNReal.ofReal (g p) := hg.continuous.measurable.ennreal_ofReal
  have h3 := lintegral_prod (μ := (Frozen.law β s (amplitude E.p σ)).toMeasure)
    (ν := (Frozen.law β s (amplitude E.q σ)).toMeasure)
    (fun p => K (cover E σ) * ENNReal.ofReal (g p)) (hgm.const_mul _).aemeasurable
  have h4 : ∫⁻ p, K (cover E σ) * ENNReal.ofReal (g p) ∂pairLaw β s E none σ = K (cover E σ) := by
    rw [lintegral_const_mul _ hgm, h2, mul_one]
  refine Eq.trans ?_ (h3.symm.trans h4)
  exact lintegral_congr fun ω => lintegral_congr fun ζ => h1 (ω, ζ)

/-- A function of the environment has the same mean when the angles of a window
are averaged with the density. -/
theorem lintegral_reduce (hν : IsFieldGibbs β e H ν) (hβ : 0 ≤ β)
    (hq : Color.Disintegrates β s E ν) (hsp : H * ⟪e.val, E.p⟫_ℝ = s)
    (hsq : H * ⟪e.val, E.q⟫_ℝ = s) (A : Finset Site) (hK : Measurable K) :
    ∫⁻ σ, K (cover E σ) ∂ν.toMeasure = ∫⁻ σ, ENNReal.ofReal (windowMass β e H A σ)⁻¹ *
      ∫⁻ ξ, (∫⁻ t, K (place E t (fillRegion A (cover E σ) ξ)) *
        ENNReal.ofReal (angleDensity β s E none (fillRegion A (cover E σ) ξ) t)
          ∂Mark.angles ↥A) * ENNReal.ofReal
            (balance β s E e H A (fillRegion A (cover E σ) ξ))⁻¹ ∂reference N A
              ∂ν.toMeasure := by
  have hc := (Color.continuous_cover E).measurable
  have he : Measurable fun σ : SpinConfiguration N => Real.exp (-exponent β e H A σ) :=
    (continuous_exponent β e H A).neg.rexp.measurable
  let Q (η : SpinConfiguration N) : ℝ≥0∞ := K η * ENNReal.ofReal (balance β s E e H A η)⁻¹
  have hQ : Measurable Q := hK.mul (measurable_balance hβ s E e H A).inv.ennreal_ofReal
  have hm : Measurable fun σ => K (cover E σ) * ENNReal.ofReal (Real.exp (-exponent β e H A σ) /
      balance β s E e H A (cover E σ)) :=
    (hK.comp hc).mul (he.div ((measurable_balance hβ s E e H A).comp hc)).ennreal_ofReal
  rw [← lintegral_weight (A := A) hβ hq hsp hsq hK, lintegral_window hν A hm]
  refine lintegral_congr fun σ => ?_
  have h1 (ξ : Pattern N A) : ENNReal.ofReal
      (Real.exp (exponent β e H A (fillRegion A σ ξ)) / windowMass β e H A σ) *
        (K (cover E (fillRegion A σ ξ)) * ENNReal.ofReal
          (Real.exp (-exponent β e H A (fillRegion A σ ξ)) /
            balance β s E e H A (cover E (fillRegion A σ ξ)))) =
      ENNReal.ofReal (windowMass β e H A σ)⁻¹ *
        Q (fillRegion A (cover E σ) fun i => E.fold (ξ i)) := by
    have h0 : 0 ≤ windowMass β e H A σ := integral_nonneg fun _ => (Real.exp_pos _).le
    rw [mul_left_comm, ← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le h0), cover_fill]
    simp only [Q]
    rw [mul_left_comm, ← ENNReal.ofReal_mul (inv_nonneg.mpr h0)]
    congr 2
    rw [Real.exp_neg]
    have := (Real.exp_pos (exponent β e H A (fillRegion A σ ξ))).ne'
    field_simp
  have hQf : Measurable fun ξ : Pattern N A => Q (fillRegion A (cover E σ) ξ) :=
    hQ.comp (continuous_fill A _).measurable
  have hff : Measurable fun (ξ : Pattern N A) i => E.fold (ξ i) :=
    (continuous_pi fun i => E.continuous_fold.comp (continuous_apply i)).measurable
  have hQ' : Measurable fun ξ : Pattern N A => Q (fillRegion A (cover E σ) fun i => E.fold (ξ i)) :=
    hQf.comp hff
  simp only [h1]
  rw [lintegral_const_mul _ hQ', lintegral_fold E A hQf]
  congr 1
  refine lintegral_congr fun ξ => ?_
  have hK' : Measurable fun t : ↥A → ℝ => K (place E t (fillRegion A (cover E σ) ξ)) *
      ENNReal.ofReal (angleDensity β s E none (fillRegion A (cover E σ) ξ) t) :=
    (hK.comp (measurable_place E _)).mul (measurable_section hβ s E _)
  rw [← lintegral_mul_const _ hK']
  refine lintegral_congr fun t => ?_
  simp only [Q, fill_points, balance_place hβ]
  rw [ENNReal.ofReal_mul (angleDensity_pos _ _ _ _ _ _).le, mul_assoc]

/-- The angles of a window have the density `angleDensity` given the rest of the
environment. -/
theorem lintegral_angle (hν : IsFieldGibbs β e H ν) (hβ : 0 ≤ β) (hs : 0 ≤ s)
    (hq : Color.Disintegrates β s E ν) (hsp : H * ⟪e.val, E.p⟫_ℝ = s)
    (hsq : H * ⟪e.val, E.q⟫_ℝ = s) (A : Finset Site) (hK : Measurable K) :
    ∫⁻ σ, K (cover E σ) ∂ν.toMeasure =
      ∫⁻ σ, angleMean β s E A K (cover E σ) ∂ν.toMeasure := by
  rw [lintegral_reduce hν hβ hq hsp hsq A hK,
    lintegral_reduce hν hβ hq hsp hsq A (measurable_angleMean hβ s E A hK)]
  simp only [angleMean_mul hβ hs hK]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local
end
