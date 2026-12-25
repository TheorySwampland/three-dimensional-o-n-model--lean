module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum.Stable
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum.Bound
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum.Interpolate

/-! The bound of the masses in a positive field, plateau/tilted.md (2) with (5). The
first two moments of a combination of two null coordinates are read from the field,
and the balanced coefficient of the eighth power is extracted by interpolation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum

open MeasureTheory
open LayerBridge.Capacity (exchange continuous_exchange)
open Product (value labels)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate

variable {I E : Type*} [Fintype I] [Fintype E] {N : ℕ+} {u v : E → I} {J : E → ℝ} {i j k : Fin N}
  {f : I → ℝ} {S : Finset I} {a t : ℝ}

/-- The angle of the source. -/
theorem exists_angle (ht : 0 < t) (ha : 0 ≤ a) :
    ∃ θ : ℂ, t * Complex.cos θ = a ∧ t * Complex.sin θ = slope a t := by
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  obtain ⟨θ, hθ⟩ := Complex.cos_surjective ((a : ℂ) / t)
  have h1 : t * Complex.cos θ = a := by rw [hθ]; field_simp
  have hs : slope a t ^ 2 = (t : ℂ) ^ 2 - a ^ 2 := by
    rw [slope]
    split_ifs with h
    · rw [← Complex.ofReal_pow, Real.sq_sqrt (by nlinarith)]; push_cast; rfl
    · rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by nlinarith)]
      push_cast; ring
  have h2 : (t * Complex.sin θ) ^ 2 = slope a t ^ 2 := by
    rw [hs, ← h1]
    linear_combination (t : ℂ) ^ 2 * Complex.sin_sq_add_cos_sq θ
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h | h
  · exact ⟨θ, h1, h⟩
  · exact ⟨-θ, by rw [Complex.cos_neg, h1], by rw [Complex.sin_neg, mul_neg, h, neg_neg]⟩

theorem turned_zero (i k : Fin N) (S : Finset I) (f : I → ℝ) (t : ℝ) (σ : I → Spin N) :
    turned i k S f t 0 σ = (t * √2 * part i S f σ : ℝ) := by
  simp only [turned, axisPart, ContinuousMap.coe_mk, Complex.cos_zero, Complex.sin_zero]
  push_cast
  ring

/-- Moments in the field as loads. -/
theorem wheel_load (i j k : Fin N) (S : Finset I) (f : I → ℝ) (t : ℝ) (P M : List (I → ℝ))
    {F : C(I → Spin N, ℂ)} (h : ∀ σ, F σ = labels i j P M σ) :
    load u v J i j (field S f t) (field S f t) P M = (wheel u v J i k S f t 0 F).re := by
  rw [load, wheel]
  refine congrArg (fun F => (cmean (exchange u v J) F).re) (funext fun σ => ?_)
  rw [loaded, field_value, turned_zero, h]

theorem wheel_im (i k : Fin N) (S : Finset I) (f : I → ℝ) (t : ℝ) {F : C(I → Spin N, ℂ)}
    (h : ∀ σ, (F σ).im = 0) : (wheel u v J i k S f t 0 F).im = 0 := by
  have hH := continuous_exchange (u := u) (v := v) (J := J) N
  have hc := continuous_wheel i k S f t 0 F
  have hs := cmean_const_mul (exchange u v J) (-Complex.I)
    (fun σ => F σ * Complex.exp (turned i k S f t 0 σ))
  have hr := cmean_re hH (continuous_const.mul hc (f := fun _ => -Complex.I))
  have hz : LeeYang.mean (exchange u v J) (fun σ => (-Complex.I * (F σ *
      Complex.exp (turned i k S f t 0 σ))).re) = 0 := by
    have : (fun σ : I → Spin N => (-Complex.I * (F σ * Complex.exp (turned i k S f t 0 σ))).re) =
        fun _ => 0 := funext fun σ => by
      rw [turned_zero, ← Complex.ofReal_exp, ← mul_assoc, Complex.re_mul_ofReal]
      simp [h]
    rw [this, LayerBridge.Capacity.mean_const hH]
  have hr' := hr.trans hz
  change (cmean (exchange u v J) fun σ => -Complex.I * (F σ *
    Complex.exp (turned i k S f t 0 σ))).re = 0 at hr'
  rw [hs] at hr'
  simpa [wheel] using hr'

theorem core_wheel {θ : ℂ} (hc : t * Complex.cos θ = a) (hs : t * Complex.sin θ = slope a t)
    (x y : I) : core (gibbs (exchange u v J)) i j k S f 4 a t x y =
      (wheel u v J i k S f t θ (lin i j Complex.I x ^ 4 * lin i j (-Complex.I) y ^ 4)).re /
        load u v J i j (field S f t) (field S f t) [] [] := by
  rw [core, mass_eq i j, corr_gibbs, wheel]
  congr 2
  refine congrArg _ (funext fun σ => ?_)
  rw [ContinuousMap.mul_apply, ContinuousMap.pow_apply, ContinuousMap.pow_apply]
  congr 2
  · simp [lin, comp, coord]
  · rw [source, turned, ← hc, ← hs]
    simp only [axisPart, ContinuousMap.coe_mk]
    push_cast
    ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum
end
