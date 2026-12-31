module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Real

/-! The magnetic calibration may be multiplied by an arbitrary formal
scale with positive constant term. Recover each scaled reference from
its square, then cancel the product of scales exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile

open Finset Filter WordJet PowerSeries
open scoped Topology

variable {σ α : Type*} {l : Filter σ} {k : ℕ}
    {p q : σ → Direction} {P Q : PowerSeries ℂ}
    {s : Finset α} {f : α → σ → Direction} {F : α → PowerSeries ℂ}

namespace Tracks

theorem replace (h : Tracks l k p P) (he : p =ᶠ[l] q) : Tracks l k q P := by
  intro i hi
  refine (h i hi).congr' ?_
  filter_upwards [he] with t ht
  rw [ht]

theorem square {r : ℝ} (h : Tracks l k (fun t => p t * p t) (P * P))
    (hr : 0 < r) (hP : coeff 0 P = (r:ℂ))
    (hp : ∀ᶠ t in l, 0 < coeff 0 (p t)) :
    Tracks l k p P := by
  let m (t) := constantCoeff (p t)
  have hp' : ∀ᶠ t in l, 0 < m t := by
    simpa only [m,coeff_zero_eq_constantCoeff_apply] using hp
  rw [coeff_zero_eq_constantCoeff_apply] at hP
  have h₀ : Tendsto m l (𝓝 r) := by
    have hh := h 0 (Nat.zero_le _)
    simp only [coeff_zero_eq_constantCoeff_apply,map_mul,hP,← Complex.ofReal_mul] at hh
    have ht : Tendsto (fun t => m t ^ 2) l (𝓝 (r^2)) := by
      simpa only [Function.comp_def,Complex.ofReal_re,m,sq] using
        (Complex.continuous_re.tendsto _).comp hh
    have hs := ht.sqrt
    rw [Real.sqrt_sq hr.le] at hs
    refine hs.congr' ?_
    filter_upwards [hp'] with t ht
    exact Real.sqrt_sq ht.le
  let u t := C (m t)⁻¹ * p t
  let U := C (Complex.ofReal (r⁻¹)) * P
  have hu : ∀ᶠ t in l, coeff 0 (u t) = 1 := by
    filter_upwards [hp'] with t ht
    rw [show u t = _ from (rfl : u t = C (m t)⁻¹ * p t),coeff_C_mul,
      coeff_zero_eq_constantCoeff_apply]
    exact inv_mul_cancel₀ ht.ne'
  have hU : coeff 0 U = 1 := by
    unfold U
    rw [coeff_C_mul,coeff_zero_eq_constantCoeff_apply,hP,← Complex.ofReal_mul,
      inv_mul_cancel₀ hr.ne',Complex.ofReal_one]
  have hu₂ : ∀ᶠ t in l, coeff 0 (u t * u t) = 1 := by
    filter_upwards [hu] with t ht
    rw [coeff_zero_eq_constantCoeff_apply,map_mul,← coeff_zero_eq_constantCoeff_apply,ht,one_mul]
  have hs : Tracks l k (fun t => u t * u t) (U*U) := by
    have hh := constant (k := k) (h₀.inv₀ hr.ne')
    have hx := (hh.mul hh).mul h
    have he {R : Type} [CommMonoid R] (x y : R) : (x*y)*(x*y) = (x*x)*(y*y) :=
      mul_mul_mul_comm x y x y
    have h₁ (t) : u t * u t = C (m t)⁻¹ * C (m t)⁻¹ * (p t * p t) := he _ _
    have h₂ : U * U = C (Complex.ofReal (r⁻¹)) * C (Complex.ofReal (r⁻¹)) * (P*P) := he _ _
    simp only [h₁,h₂]
    exact hx
  have hw := (constant h₀).mul (hs.root hu₂ hU (fun _ _ => rfl))
  have he : C (r:ℂ) * U = P := by
    unfold U
    rw [← mul_assoc,← map_mul,← Complex.ofReal_mul,mul_inv_cancel₀ hr.ne',Complex.ofReal_one,
      map_one,one_mul]
  rw [he] at hw
  refine hw.replace ?_
  filter_upwards [hu,hu₂,hp'] with t ht ht₂ ht'
  rw [← referenceRoot_unique ht₂ ht rfl]
  unfold u
  rw [← mul_assoc,← map_mul,mul_inv_cancel₀ ht'.ne',map_one,one_mul]

theorem prod_scaled {w b : α → σ → Direction} {U : α → PowerSeries ℂ}
    (ha : Tracks l k (fun t => (∏ i ∈ s, w i t) * p t) P)
    (hw : ∀ i ∈ s, ∀ᶠ t in l, 0 < constantCoeff (w i t))
    (hb : ∀ i ∈ s, ∀ᶠ t in l, 0 < constantCoeff (b i t))
    (hU : ∀ i ∈ s, ∃ r > (0:ℝ), coeff 0 (U i) = (r:ℂ))
    (h : ∀ i ∈ s, Tracks l k
      (fun t => (w i t * b i t) * (w i t * b i t)) (U i * U i)) :
    Tracks l k (fun t => p t * ∏ i ∈ s, (b i t)⁻¹) (P * ∏ i ∈ s, (U i)⁻¹) := by
  have ht (i) (hi : i ∈ s) : Tracks l k (fun t => (w i t * b i t)⁻¹) (U i)⁻¹ := by
    obtain ⟨r,hr,hr'⟩ := hU i hi
    refine ((h i hi).square hr hr' ?_).inv ?_
    · filter_upwards [hw i hi,hb i hi] with t h₁ h₂
      rw [coeff_zero_eq_constantCoeff_apply,map_mul]
      exact mul_pos h₁ h₂
    rw [← coeff_zero_eq_constantCoeff_apply,hr']
    exact Complex.ofReal_ne_zero.mpr hr.ne'
  refine (ha.mul (Tracks.prod ht)).replace ?_
  filter_upwards [(eventually_all_finset s).mpr hw] with t ht
  have he (i) (hi : i ∈ s) : w i t * (w i t * b i t)⁻¹ = (b i t)⁻¹ := by
    rw [PowerSeries.mul_inv_rev,mul_left_comm,PowerSeries.mul_inv_cancel _ (ht i hi).ne',mul_one]
  rw [mul_comm _ (p t),mul_assoc,← prod_mul_distrib]
  exact congrArg (p t * ·) (prod_congr rfl he)

end Tracks

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile
end
