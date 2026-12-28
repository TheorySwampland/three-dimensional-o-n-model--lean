module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Window.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Log

/-! # A uniform comparison between the magnetic and retained heat scales -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone

open Critical NonGaussian Threshold Real

variable {ν : Grid.Law} {R γ η b : ℝ} {s : ℕ}

theorem magneticUnit_sq (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R) :
    magneticUnit ν R ^ 2 = R^3 / boxSum ν (2 * ⌊R⌋₊) := by
  have ht := boxSum_pos hν (2 * ⌊R⌋₊)
  rw [magneticUnit, Grid.normalization, mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
  field_simp

theorem magneticUnit_mul_density (hν : IsFreeBoundaryState betaChi ν)
    (hR : 0 < R) (hs : 1 ≤ s) (hs' : (s:ℝ) ≤ R) :
    magneticUnit ν R * sqrt (boxDensity ν s) ≤ (R/s) ^ (3/2:ℝ) := by
  have hb : boxSum ν s ≤ boxSum ν (2 * ⌊R⌋₊) :=
    boxSum_mono hν (by have := Nat.le_floor hs'; omega)
  have ht := boxSum_pos hν (2 * ⌊R⌋₊)
  have hpos : (0:ℝ) < s := by exact_mod_cast hs
  have hd := boxDensity_pos hν hs
  apply (sq_le_sq₀ (mul_nonneg (magneticUnit_nonneg ν hR.le) (sqrt_nonneg _))
    (by positivity)).mp
  rw [mul_pow, magneticUnit_sq hν hR, Real.sq_sqrt hd.le, boxDensity,
    ← Real.rpow_mul_natCast (by positivity : 0 ≤ R/s), Nat.cast_two,
    show (3/2:ℝ)*2 = (3:ℕ) by norm_num, Real.rpow_natCast, div_pow]
  field_simp
  exact hb

theorem reserve_le_scale (hR : 0 < R) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (hη : 0 < η) (hη' : η ≤ 1) (b : ℝ) : (reserve R γ η b : ℝ) ≤ R := by
  unfold reserve
  have ht : R * γ * η * exp (-|b|) ≤ R :=
    (mul_le_of_le_one_right (by positivity)
      (exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _)))).trans
      ((mul_le_of_le_one_right (by positivity) hη').trans
        (mul_le_of_le_one_right hR.le hγ'))
  exact (Nat.floor_le (by positivity)).trans (by linarith)

theorem reserve_ratio (hR : 0 < R) (hγ : 0 < γ) (hη : 0 < η)
    (hh : 64 ≤ R * γ * η * exp (-|b|)) :
    R / reserve R γ η b ≤ 64 * (γ*η)⁻¹ * exp |b| := by
  have hs : (0:ℝ) < reserve R γ η b := by exact_mod_cast reserve_pos hh
  rw [div_le_iff₀ hs]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (reserve_ge hh) (by positivity))
  rw [exp_neg]
  field_simp

theorem reserve_power (hR : 0 < R) (hγ : 0 < γ) (hη : 0 < η)
    (hh : 64 ≤ R * γ * η * exp (-|b|)) :
    (R / reserve R γ η b) ^ (3/2:ℝ) ≤
      (64:ℝ) ^ (3/2:ℝ) * (γ*η)^(-(3/2:ℝ)) * exp (3*|b|/2) := by
  refine (Real.rpow_le_rpow (by positivity) (reserve_ratio hR hγ hη hh) (by norm_num :
    0 ≤ (3/2:ℝ))).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num)
    (by positivity), Real.inv_rpow (by positivity), Real.rpow_neg (by positivity),
    ← Real.exp_mul]
  ring_nf

theorem reserve_log (hR : 2 ≤ R) (hs : (s:ℝ) ≤ R) :
    sqrt (log (2+s)) ≤ 2 * sqrt (log R) := by
  have h₀ : 0 < R := by linarith
  have h : log (2+s) ≤ 2 * log R := by
    have ht := log_le_log (by positivity : (0:ℝ) < 2+s)
      (show 2+(s:ℝ) ≤ R^2 by nlinarith)
    rwa [Real.log_pow, Nat.cast_two] at ht
  have hq : 0 ≤ log R := Real.log_nonneg (by linarith)
  exact sqrt_le_iff.mpr ⟨by positivity, by rw [mul_pow, sq_sqrt hq]; linarith⟩

/-- The common price for one retained, normalized magnetic leg. -/
def price (R A γ η b : ℝ) : ℝ :=
  (2 * A * (64:ℝ) ^ (3/2:ℝ)) * (γ*η)^(-(3/2:ℝ)) * exp (3*|b|/2) * sqrt (log R)

theorem normalized_price (hν : IsFreeBoundaryState betaChi ν) (hR : 2 ≤ R)
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hη : 0 < η) (hη' : η ≤ 1) {A : ℝ} (hA : 0 ≤ A)
    (hh : 64 ≤ R * γ * η * exp (-|b|)) :
    let s := reserve R γ η b
    magneticUnit ν R * (A * sqrt (boxDensity ν s) * sqrt (log (2+s))) ≤ price R A γ η b := by
  intro s
  have hr : 0 < R := by linarith
  have hs : (s:ℝ) ≤ R := reserve_le_scale hr hγ hγ' hη hη' b
  have he := (magneticUnit_mul_density hν hr (reserve_pos hh) hs).trans
    (reserve_power hr hγ hη hh)
  have hq := mul_le_mul (mul_le_mul_of_nonneg_left he hA) (reserve_log hR hs)
    (sqrt_nonneg _) (by positivity)
  refine (le_of_eq ?_).trans (hq.trans_eq ?_)
  · ring
  · unfold price
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone
end
