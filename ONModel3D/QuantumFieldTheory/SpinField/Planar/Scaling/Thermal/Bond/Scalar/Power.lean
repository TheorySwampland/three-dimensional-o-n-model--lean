module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Scalar.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Relative
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Relative.Power

/-! The lower relative power with respect to two magnetic legs.
Combine it with the upper comparison against four legs, using the same
exponent, initial segment and physical units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Filter MeasureTheory
open NonGaussian (betaChi)
open NonGaussian.Threshold (axial axial_pos)

variable {ν : State} {S : LatticeFamily} {f : RealTest} {hS : IsRawField S} {η : ℝ}

def two (ν : State) (η : ℝ) (n : ℕ) :=
  (n : ℝ) ^ η * Unit.p ν n / axial ν n

theorem two_pos (hν : IsFreeBoundaryState betaChi ν) (η : ℝ) (n : ℕ) (hn : 0 < n) :
    0 < two ν η n :=
  div_pos (mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _) (Unit.p_pos hν _))
    (axial_pos hν _)

theorem two_contract (hν : IsFreeBoundaryState betaChi ν)
    (hη : ∀ᶠ n in atTop, 2 ^ η * (Unit.p ν (2*n) / Unit.p ν n) < axial ν (2*n) / axial ν n) :
    ∀ᶠ n in atTop, two ν η (2*n) ≤ two ν η n := by
  filter_upwards [hη] with n hn
  rw [← mul_div_assoc, div_lt_div_iff₀ (Unit.p_pos hν _) (axial_pos hν _)] at hn
  rw [two, two, div_le_div_iff₀ (axial_pos hν _) (axial_pos hν _), Nat.cast_mul,
    Nat.cast_two, Real.mul_rpow zero_le_two (Nat.cast_nonneg _)]
  apply le_trans (b := (n : ℝ) ^ η * (axial ν (2*n) * Unit.p ν n))
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hn.le (by positivity))
    ring
  · exact le_of_eq (by ring)

theorem Recovers.two_between (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ m : ℕ, n ≤ m → m ≤ 2*n →
      two ν η m ≤ 4 * 2 ^ η * two ν η n := by
  filter_upwards [h.axial_step hν hf] with n hn m hm hm'
  have hg := hn.trans (mul_le_mul_of_nonneg_left
    (NonGaussian.Threshold.axial_antitone hν hm') (by norm_num))
  have hw := Real.rpow_le_rpow (Nat.cast_nonneg m)
    (show (m : ℝ) ≤ 2 * (n : ℝ) by exact_mod_cast hm') hη.le
  rw [two, two, ← mul_div_assoc, div_le_div_iff₀ (axial_pos hν _) (axial_pos hν _)]
  have hb := mul_le_mul hw (Unit.p_antitone hν hm) (Unit.p_nonneg ν _) (by positivity)
  refine (mul_le_mul hb hg (axial_pos hν _).le
    (mul_nonneg (by positivity) (Unit.p_nonneg ν _))).trans_eq ?_
  rw [Real.mul_rpow zero_le_two (Nat.cast_nonneg _)]
  ring

theorem Recovers.two_axial (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (hs : ∀ Q ∈ clusterLaws ν S f, ∀ Δ e, Detected Q Δ e → 2*Δ < e) :
    ∃ η C : ℝ, 0 < η ∧ η ≤ 1/1000 ∧ 0 < C ∧ ∀ r R : ℕ, 0 < r → r ≤ R →
      ((R : ℝ) / r) ^ η * (axial ν r / axial ν R) ≤ C * (Unit.p ν r / Unit.p ν R) := by
  obtain ⟨η,hη,hη',hd⟩ := h.two_step hν hf hs
  have ht := cost_tail (by positivity : (0 : ℝ) < 4 * 2 ^ η) (two_contract hν hd)
    (h.two_between hν hf hη)
  obtain ⟨C,hC,hb⟩ := cost_bound (two_pos hν η) ht
  refine ⟨η,C,hη,hη',hC,fun r R hr hR => ?_⟩
  have hx : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hy : 0 < (R : ℝ) := Nat.cast_pos.mpr (hr.trans_le hR)
  have hp := Unit.p_pos hν R
  have hg := axial_pos hν r
  have hg' := axial_pos hν R
  have hh := hb r R hr hR
  rw [two,two] at hh
  rw [Real.div_rpow hy.le hx.le]
  field_simp at hh ⊢
  linarith only [hh]

theorem Recovers.relative_of_strict (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (hs : ∀ Q ∈ clusterLaws ν S f, ∀ Δ e, Detected Q Δ e → 2*Δ < e) :
    ∃ η c C : ℝ, 0 < η ∧ η ≤ 1/1000 ∧ 0 < c ∧ 0 < C ∧ ∀ r R : ℕ, 0 < r → r ≤ R →
      c * ((R : ℝ) / r) ^ η * (b ν S f r / b ν S f R)^2 ≤ Unit.p ν r / Unit.p ν R ∧
      Unit.p ν r / Unit.p ν R ≤ C * ((r : ℝ) / R) ^ η * (b ν S f r / b ν S f R)^4 := by
  obtain ⟨η,A,hη,hη',hA,ha⟩ := h.two_axial hν hf hs
  obtain ⟨C,hC,hc⟩ := h.four_magnetic hν hf
  obtain ⟨B,hB,hb⟩ := h.b_comparable hν hf
  refine ⟨η,(B^2*A)⁻¹,C,hη,hη',by positivity,hC,fun r R hr hR => ?_⟩
  have hx : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hy : 0 < (R : ℝ) := Nat.cast_pos.mpr (hr.trans_le hR)
  constructor
  · have hh : (b ν S f r / b ν S f R)^2 ≤ B^2 * (axial ν r / axial ν R) := by
      rw [div_pow,← mul_div_assoc, div_le_div_iff₀ (sq_pos_of_pos (b_pos ν S f R))
        (axial_pos hν R)]
      exact (mul_le_mul (hb r).2 (hb R).1 (axial_pos hν _).le
        (mul_nonneg hB.le (axial_pos hν _).le)).trans_eq (by ring)
    rw [mul_assoc, inv_mul_le_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left hh (by positivity :
      0 ≤ ((R : ℝ)/r)^η)).trans ?_
    rw [mul_left_comm, mul_assoc (B^2)]
    exact mul_le_mul_of_nonneg_left (ha r R hr hR) (sq_nonneg _)
  · exact (hc r R hr hR).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge
        (div_pos hx hy) ((div_le_one hy).mpr (Nat.cast_le.mpr hR)) hη') hC.le)
      (Even.pow_nonneg (by decide : Even 4) _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
end
