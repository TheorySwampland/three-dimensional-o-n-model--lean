module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Auxiliary
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Pair.Positive

/-! The units at a fixed number of dyadic scales above a joint limit. The two axial values lose at most a constant factor over these scales, so the bounds of a record pass to the larger scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm

open MeasureTheory Filter
open Bridge.Chain.Adaptive
open Critical (slidingConstant slidingConstant_pos)
open Harmonic (Limit.Joint)
open NearLeg (width)
open Qualification (amplitude amplitude_pos)
open Threshold (axial axial_pos boxDensity boxDensity_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ι : Type*} {f : Filter ι} {v : ι → ℕ} {η p A : ℝ}

/-- Both axial values lose at most a constant factor over k dyadic scales. -/
theorem units_lower (hj : Limit.Joint ν η f v) (k : ℕ) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ᶠ i in f,
    c * axial ν (2^(v i)) ≤ axial ν (2^(v i+k)) ∧ c * amplitude ν (2^(v i)) ≤ amplitude ν (2^(v i+k)) := by
  obtain ⟨a,ha,h₁⟩ := Harmonic.Pair.fixed_lower hj .magnetic (2^k)
  obtain ⟨b,hb,h₂⟩ := Harmonic.Pair.fixed_lower hj .double (2^k)
  refine ⟨min 1 (min a (Real.sqrt b)),by positivity,min_le_left _ _,?_⟩
  filter_upwards [h₁,h₂] with i i₁ i₂
  have hx : (Pi.single 0 ((2^(v i+k):ℕ):ℤ) : Site) ∈ box (2^k*2^(v i)) := by
    rw [Critical.mem_box_norm,Pi.norm_single,Int.norm_natCast,pow_add,mul_comm]
  have hg := (axial_pos hj.free (2^(v i))).le
  have hd := (amplitude_pos hj.free (2^(v i))).le
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hg) ?_
    exact i₁ _ hx
  · refine le_trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hd) ?_
    rw [amplitude,amplitude,← Real.sqrt_mul hb.le]
    exact Real.sqrt_le_sqrt (i₂ _ hx)

/-- The width above the scale 2^v is at most its value at this scale. -/
theorem width_above (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) {v j : ℕ} (h : v ≤ j)
    (hA : 1 ≤ A) (hw : width ν p v ≤ A * amplitude ν (2^v)) : width ν p j ≤ A * amplitude ν (2^v) := by
  have hb := (amplitude_pos hν (2^v)).le
  rw [width,Long.Range.dyadicWeight]
  refine Finset.sup'_le _ _ fun i hi => ?_
  have hij := Finset.mem_Iic.mp hi
  rcases le_total i v with hiv | hiv
  · refine le_trans ?_ (hw.trans' (Finset.le_sup' (fun i => ((2:ℝ)^i/2^v)^p * amplitude ν (2^i))
      (Finset.mem_Iic.mpr hiv)))
    refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) ?_ hp) (amplitude_pos hν _).le
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ one_le_two h)
  · have h₁ : ((2:ℝ)^i/2^j)^p ≤ 1 := Real.rpow_le_one (by positivity)
      ((div_le_one (by positivity)).mpr (pow_le_pow_right₀ one_le_two hij)) hp
    calc _ ≤ 1 * amplitude ν (2^i) := mul_le_mul_of_nonneg_right h₁ (amplitude_pos hν _).le
      _ ≤ 1 * amplitude ν (2^v) := mul_le_mul_of_nonneg_left
        (amplitude_anti hν (Nat.pow_le_pow_right (by norm_num) hiv)) zero_le_one
      _ ≤ _ := mul_le_mul_of_nonneg_right hA hb

/-- A record bounds all units also at a scale which is larger by a fixed factor. -/
theorem record_shift (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) {v k : ℕ} {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1)
    (h : Record ν p A v) (h₁ : c * axial ν (2^v) ≤ axial ν (2^(v+k)))
    (h₂ : c * amplitude ν (2^v) ≤ amplitude ν (2^(v+k))) :
    Record ν p ((1+slidingConstant)*(A/c)) (v+k) := by
  have hA := h.one
  have hs := slidingConstant_pos
  have hAc : A ≤ A/c := le_div_self (by linarith) hc hc'
  have hAc₁ : 1 ≤ A/c := hA.trans hAc
  have hk : A/c ≤ (1+slidingConstant)*(A/c) := le_mul_of_one_le_left (by positivity) (by linarith)
  have ha := (axial_pos hν (2^(v+k))).le
  have hb := (amplitude_pos hν (2^(v+k))).le
  have ha₀ := (axial_pos hν (2^v)).le
  have hb₀ := (amplitude_pos hν (2^v)).le
  have k₁ : axial ν (2^v) ≤ c⁻¹ * axial ν (2^(v+k)) := (le_inv_mul_iff₀ hc).mpr h₁
  have k₂ : amplitude ν (2^v) ≤ c⁻¹ * amplitude ν (2^(v+k)) := (le_inv_mul_iff₀ hc).mpr h₂
  refine ⟨hAc₁.trans hk,fun j t ht => ?_,fun j t ht => ?_,fun j => ?_⟩
  · have ht₁ : 1 ≤ ((2:ℝ)^t)^p := Real.one_le_rpow (one_le_pow₀ one_le_two) hp
    rcases le_total j v with hjv | hjv
    · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hjv
      have hts : ((2:ℝ)^s)^p ≤ ((2:ℝ)^t)^p :=
        Real.rpow_le_rpow (by positivity) (pow_le_pow_right₀ one_le_two (by omega)) hp
      calc _ ≤ A * ((2:ℝ)^s)^p * amplitude ν (2^(j+s)) := h.width j s rfl
        _ ≤ A * ((2:ℝ)^t)^p * (c⁻¹ * amplitude ν (2^(j+s+k))) := by gcongr
        _ = A/c * ((2:ℝ)^t)^p * amplitude ν (2^(j+s+k)) := by ring
        _ ≤ _ := by gcongr
    · have h₀ := h.width v 0 rfl
      rw [pow_zero,Real.one_rpow,mul_one] at h₀
      calc _ ≤ A * amplitude ν (2^v) := width_above hν hp hjv hA h₀
        _ ≤ A * (c⁻¹ * amplitude ν (2^(v+k))) := by gcongr
        _ = A/c * 1 * amplitude ν (2^(v+k)) := by ring
        _ ≤ _ := by gcongr
  · have ht₁ : 1 ≤ ((2:ℝ)^t)^3 := one_le_pow₀ (one_le_pow₀ one_le_two)
    rcases le_total j v with hjv | hjv
    · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hjv
      have hts : ((2:ℝ)^s)^3 ≤ ((2:ℝ)^t)^3 :=
        pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ one_le_two (by omega)) 3
      calc _ ≤ A * ((2:ℝ)^s)^3 * axial ν (2^(j+s)) := h.density j s rfl
        _ ≤ A * ((2:ℝ)^t)^3 * (c⁻¹ * axial ν (2^(j+s+k))) := by gcongr
        _ = A/c * ((2:ℝ)^t)^3 * axial ν (2^(j+s+k)) := by ring
        _ ≤ _ := by gcongr
    · have h₀ := h.density v 0 rfl
      rw [pow_zero,one_pow,mul_one] at h₀
      calc _ ≤ slidingConstant * boxDensity ν (2^v) := density_far hν (by positivity)
              (Nat.pow_le_pow_right (by norm_num) hjv)
        _ ≤ slidingConstant * (A * (c⁻¹ * axial ν (2^(v+k)))) := by gcongr; exact h₀.trans (by gcongr)
        _ = slidingConstant * (A/c) * 1 * axial ν (2^(v+k)) := by ring
        _ ≤ _ := by
          gcongr
          linarith
  · exact (h.decay j).trans (mul_le_mul_of_nonneg_right (hAc.trans hk) (boxDensity_pos hν (by positivity)).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm
end
