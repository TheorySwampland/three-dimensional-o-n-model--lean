module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.PairTile

/-! For contact radius 1/s, use the least integer tile side covering
that radius. Once the mesh is smaller, rounding costs a factor of two
and the shell sum leaves one power of 1/s. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {a : Spacing} {s : ℕ}

def contactSide (a : Spacing) (s : ℕ) : ℕ := ⌈(s:ℝ)⁻¹ / a.val⌉₊

theorem contactSide_pos (a : Spacing) (hs : 0 < s) : 0 < contactSide a s :=
  Nat.ceil_pos.mpr (div_pos (by positivity) a.property)

theorem contactSide_lower (a : Spacing) (s : ℕ) :
    (s:ℝ)⁻¹ ≤ a.val * contactSide a s := (div_le_iff₀' a.property).mp (Nat.le_ceil _)

theorem contactSide_upper (ha : a.val ≤ (s:ℝ)⁻¹) :
    a.val * contactSide a s ≤ 2 * (s:ℝ)⁻¹ := by
  have h := mul_le_mul_of_nonneg_left
    (Nat.ceil_lt_add_one (div_nonneg (inv_nonneg.mpr (Nat.cast_nonneg s)) a.property.le)).le
    a.property.le
  rw [mul_add,mul_div_cancel₀ _ a.property.ne',mul_one] at h
  unfold contactSide
  linarith only [h,ha]

theorem contactSide_ratio (ha : a.val ≤ (s:ℝ)⁻¹) :
    (contactSide a s : ℝ) / meshRadius a ≤ 4 / s := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_left (inv_meshRadius_le a)
    (Nat.cast_nonneg (α := ℝ) (contactSide a s)),contactSide_upper ha]

theorem contactSide_fits (hs : 16 ≤ s) (ha : a.val ≤ (s:ℝ)⁻¹) :
    4 * contactSide a s ≤ meshRadius a := by
  have hs' : 16 ≤ (s:ℝ) := by exact_mod_cast hs
  have hn : 0 < (meshRadius a:ℝ) := Nat.cast_pos.mpr (meshRadius_pos _)
  have h := (contactSide_ratio ha).trans (show 4 / (s:ℝ) ≤ 1/4 by
    rw [div_le_iff₀ (by linarith : 0 < (s:ℝ))]
    linarith)
  have hh := (div_le_iff₀ hn).mp h
  exact_mod_cast (show 4 * (contactSide a s:ℝ) ≤ meshRadius a by linarith)

def contactConstant (R : ℕ) (D : ℝ) : ℝ :=
  7200 * (D^2 * (fourthConstant * 20^6)) * (26 * (2*(R:ℝ)+3)^5)

theorem contactConstant_nonneg (R : ℕ) (D : ℝ) : 0 ≤ contactConstant R D := by
  have := fourthConstant_pos
  unfold contactConstant
  positivity

theorem contact_estimate (hs : 0 < s) (ha : a.val ≤ (s:ℝ)⁻¹) (R : ℕ) (D : ℝ) :
    7200 * (D^2 * (fourthConstant * ((5*(contactSide a s:ℝ)/meshRadius a)^3)^2)) *
      (26 * (2*(((R*s:ℕ):ℝ)+1)+1)^5) ≤ contactConstant R D / s := by
  have hc := fourthConstant_pos
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have h : 5 * (contactSide a s:ℝ) / meshRadius a ≤ 20 / s := by
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left (contactSide_ratio ha) (by norm_num : (0:ℝ) ≤ 5)).trans_eq
      (by ring)
  have hR : 2*(((R*s:ℕ):ℝ)+1)+1 ≤ (2*(R:ℝ)+3)*s := by push_cast; linarith
  rw [← pow_mul]
  calc
    _ ≤ 7200 * (D^2 * (fourthConstant * (20/(s:ℝ))^6)) *
        (26 * ((2*(R:ℝ)+3)*s)^5) := by gcongr
    _ = _ := by
      have hs0 : (s:ℝ) ≠ 0 := by positivity
      unfold contactConstant
      field_simp

theorem readVariance_lattice_contact {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
    (hr : IsReflectionPositiveState ν.toMeasure) (hp : HasPositiveSpinMoments ν)
    (he : HasComponentPressure ν) (hν : IsSpinSymmetric ν)
    (hs : 16 ≤ s) (ha : a.val ≤ (s:ℝ)⁻¹) {R : ℕ} {D : ℝ} (hD : 0 ≤ D)
    {w : (Fin 2 → Site) → ℂ} (hw : ∀ z, w z ≠ 0 → a.val * dist (z 1) (z 0) ≤ (s:ℝ)⁻¹)
    (hz : ∀ z, w z ≠ 0 → a.val * ‖z 0‖ ≤ R) (hb : ∀ z, ‖w z‖ ≤ D)
    (S : Finset Site) (l : Fin 2 → Fin N) :
    readVariance ν (spinPolynomial S l (fun z => (amplitude ν (meshRadius a) : ℂ)^2 * w z)) ≤
      contactConstant R D / s := by
  have hs' : 0 < s := by omega
  refine (readVariance_pair hr hp he hν (contactSide_pos a hs') (contactSide_fits hs ha)
    ?_ ?_ hD hb S l).trans (contact_estimate hs' ha R D)
  · intro z h
    exact le_of_mul_le_mul_left ((hw z h).trans (contactSide_lower a s)) a.property
  intro z h
  apply le_of_mul_le_mul_left _ a.property
  refine (hz z h).trans ?_
  rw [← mul_assoc,Nat.cast_mul]
  have h1 := mul_le_mul_of_nonneg_right (contactSide_lower a s)
    (show 0 ≤ (R:ℝ)*s by positivity)
  rw [mul_left_comm,inv_mul_cancel₀ (by positivity : (s:ℝ) ≠ 0),mul_one] at h1
  exact h1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
