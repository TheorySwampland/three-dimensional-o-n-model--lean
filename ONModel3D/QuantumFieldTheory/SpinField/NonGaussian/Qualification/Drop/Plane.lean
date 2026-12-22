module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Drop.Pair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two scales for a positive-gap difference. The short-scale difference
decays quadratically in the transverse separation. At the long scale a
fixed transverse square incurs a small variation relative to g(r). -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification

open MeasureTheory Threshold

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {x : Site} {r b q H m : ℕ}

/-- Remove both signs using the magnetic reflection order. -/
theorem transverse_signed (hν : IsFreeBoundaryState betaChi ν) (hrb : r ≤ b)
    {i j : Fin 3} (hij : i ≠ j) (hj : x j = 0) {d : ℤ}
    (hi : 4*b + 2*d.natAbs ≤ (x i).natAbs) :
    |twoPoint ν x - twoPoint ν (x + Pi.single j d)| ≤
      (d.natAbs : ℝ)^2 / ((b : ℝ) + 1)^2 * axial ν r := by
  have he : (fun l => |(x + Pi.single j d : Site) l|) =
      (fun l => |x l|) + (Pi.single j ((d.natAbs : ℕ) : ℤ) : Site) := by
    funext l
    by_cases hl : l = j <;> simp [hl, hj]
  rw [← (magnetic_order hν).abs_coord x, ← (magnetic_order hν).abs_coord (x + _), he]
  apply transverse_curvature hν hrb hij (by simp [hj])
  rw [← Int.natCast_natAbs]
  exact_mod_cast hi

theorem short_difference_le (hν : IsFreeBoundaryState betaChi ν) (hx : x 0 = 0)
    (r : ℕ) : planeDiff ν r r x ≤ axial ν r := by
  unfold planeDiff planeValue
  refine (sub_le_self _ (twoPoint_nonneg hν _)).trans ?_
  have he : (x + Pi.single 0 (r : ℤ) : Site) 0 = (r : ℤ) := by simp [hx]
  have h := twoPoint_le_axial hν (x + Pi.single 0 (r : ℤ)) 0
  rwa [he, Int.natAbs_natCast] at h

theorem short_difference_far (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r)
    (hq : 0 < q) (hx : x 0 = 0) {i : Fin 3} (hi : i ≠ 0)
    (hfar : 16*r*q ≤ (x i).natAbs) :
    planeDiff ν r r x ≤ 5 / (q : ℝ)^2 * axial ν r := by
  have hrb : r ≤ r*q := Nat.le_mul_of_pos_right r hq
  rw [mul_assoc 16] at hfar
  have hh (t : ℕ) (ht : t ≤ 2*r) :=
    transverse_signed hν hrb hi hx (d := (t : ℤ)) (by rw [Int.natAbs_natCast]; omega)
  have h₁ := hh r (by omega)
  have h₂ := hh (r+r) (by omega)
  simp only [Int.natAbs_natCast] at h₁ h₂
  rw [Nat.cast_add (R := ℝ)] at h₂
  have hc : (r : ℝ)^2 / ((↑(r*q : ℕ) : ℝ) + 1)^2 ≤ 1 / (q : ℝ)^2 := by
    rw [Nat.cast_mul, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) _
  have hk := mul_le_mul_of_nonneg_right hc (axial_nonneg hν r)
  rw [show ((r : ℝ) + r)^2 / ((↑(r*q : ℕ) : ℝ) + 1)^2 * axial ν r =
    4 * ((r : ℝ)^2 / ((↑(r*q : ℕ) : ℝ) + 1)^2 * axial ν r) by ring] at h₂
  rw [show 5 / (q : ℝ)^2 * axial ν r = 5 * (1 / (q : ℝ)^2 * axial ν r) by ring]
  unfold planeDiff planeValue
  linarith only [(abs_le.mp h₁).1, (abs_le.mp h₂).2, hk]

/-- Bound the variation of the plane value by changing its two
transverse coordinates one at a time. -/
theorem plane_deviation (hν : IsFreeBoundaryState betaChi ν) (hrb : r ≤ b)
    (hH : H ≤ b) (hx : x 0 = 0) (hx₁ : (x 1).natAbs ≤ H) (hx₂ : (x 2).natAbs ≤ H) :
    axial ν (8*b) - planeValue ν (8*b) x ≤
      2 * ((H : ℝ)^2 / ((b : ℝ) + 1)^2) * axial ν r := by
  let y : Site := Pi.single 0 (↑(8*b : ℕ) : ℤ)
  let z := y + (Pi.single 1 (x 1) : Site)
  have step (u : Site) (j : Fin 3) (hj : 0 ≠ j) (hu : u 0 = (8*b : ℕ))
      (hz : u j = 0) (ht : (x j).natAbs ≤ H) :
      twoPoint ν u - twoPoint ν (u + Pi.single j (x j)) ≤
        (H : ℝ)^2 / ((b : ℝ) + 1)^2 * axial ν r := by
    refine ((le_abs_self _).trans (transverse_signed hν hrb hj hz
      (by rw [hu, Int.natAbs_natCast]; omega))).trans ?_
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr ht) _) (by positivity))
      (axial_nonneg hν _)
  have h₁ := step y 1 (by decide) (by simp [y]) (by simp [y]) hx₁
  have h₂ := step z 2 (by decide) (by simp [z,y]) (by simp [z,y]) hx₂
  have he : z + Pi.single 2 (x 2) = x + y := by
    ext i
    fin_cases i <;> simp [z, y, hx]
  rw [he] at h₂
  change twoPoint ν y - twoPoint ν z ≤ _ at h₁
  change twoPoint ν y - twoPoint ν (x + y) ≤ _
  linarith only [h₁, h₂]

/-- Scale t = 256 m^7 r and transverse displacement at most 16 m^6 r
in each coordinate. Taking a transfer difference gives an additional
m^(-7) after the quadratic transverse estimate. -/
theorem long_difference (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r)
    (hm : 0 < m) (hx : x 0 = 0)
    (hx₁ : (x 1).natAbs ≤ 16*r*m^6) (hx₂ : (x 2).natAbs ≤ 16*r*m^6) :
    axial ν (256*r*m^7) - axial ν (256*r*m^7 + r) ≤
      planeDiff ν (256*r*m^7) r x + 2 / (m : ℝ)^8 * axial ν r := by
  let H := 16*r*m^6
  let b := H*m
  have hb : b = 16*r*m^7 := by unfold b H; ring
  have hH : H ≤ b := Nat.le_mul_of_pos_right H hm
  have hrb : r ≤ b :=
    le_trans (show r ≤ 16*r by omega)
      ((Nat.le_mul_of_pos_right (16*r) (by positivity : 0 < m^6)).trans hH)
  have he : 256*r*m^7 = 8*b + 8*b := by rw [hb]; ring
  have hpos : 0 < b := hr.trans_le hrb
  have hc : (H : ℝ)^2 / ((b : ℝ)+1)^2 ≤ 1 / (m : ℝ)^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow,
      ← Nat.cast_mul, show H*m = b from rfl]
    exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) _
  have hu : (r : ℝ) / (2 * (↑(8*b : ℕ) : ℝ) + 1) ≤ 1 / (m : ℝ)^6 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hle : r * m^6 ≤ b := le_trans
      (Nat.mul_le_mul_right _ (by omega : r ≤ 16*r)) hH
    exact_mod_cast (show r*m^6 ≤ 2 * (8*b) + 1 by omega)
  rw [he, ← sub_le_iff_le_add']
  refine (plane_variation hν hx (8*b) (8*b) r).trans ?_
  have ha := axial_nonneg hν r
  have hd := (plane_deviation hν hrb hH hx hx₁ hx₂).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc zero_le_two) ha)
  refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans ?_
  exact (mul_le_mul_of_nonneg_right hu (by positivity)).trans_eq (by field_simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification
