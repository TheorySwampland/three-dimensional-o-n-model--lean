module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Potter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Arm.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Relative
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Regular
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Window.Unit

/-!
# Strict magnetic and axial exponents in both directions
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement


open Critical Critical.Interaction Scaling Filter
open MeasureTheory NonGaussian QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {Δ : ℝ} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}

private theorem all_units (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ r : ℕ+,
      (r.val : ℝ)^3 ≤ (B * (z (inverseWidth r)).val)^2 * boxSum ν r.val := by
  let u := varianceUnit ν (NonGaussian.Mesh.input_of_free hν).positive.twoPoint_nonneg
  obtain ⟨B,hB,hb⟩ := Mesh.Rotation.varianceUnit_le hν hS h
  obtain ⟨N,hN⟩ := eventually_atTop.mp (tendsto_inverseWidth.eventually hb)
  obtain ⟨C,_,hc⟩ := SmallWindow.finite_width_bound
    (fun r => (u (inverseWidth r)).val / (z (inverseWidth r)).val) N
  refine ⟨max B C,lt_max_of_lt_left hB,?_⟩
  intro r
  apply lower_unit hν r
  rcases le_total N r with hr | hr
  · exact (hN r hr).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (z _).property.le)
  · exact (div_le_iff₀ (z _).property).mp ((hc r hr).trans (le_max_right _ _))

private theorem compare_upper {r R x y u v B C D q : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hx : 0 < x) (hy : 0 < y) (hu : 0 < u)
    (hv : 0 < v) (hl : r^3 ≤ (B*u)^2 * x)
    (hh : v * Real.sqrt (y/R^3) ≤ C) (hd : u ≤ D * (r/R)^q * v) :
    y/x ≤ B^2 * D^2 * C^2 * (R/r)^(3-2*q) := by
  have hh' : v^2 * y ≤ C^2 * R^3 := by
    have hk := pow_le_pow_left₀ (by positivity) hh 2
    rw [mul_pow, Real.sq_sqrt (by positivity), ←mul_div_assoc, div_le_iff₀ (by positivity)] at hk
    exact hk
  apply (div_le_iff₀ hx).mpr
  apply le_of_mul_le_mul_left _ (pow_pos hr 3)
  calc
    r^3 * y ≤ (B*u)^2 * x * y := mul_le_mul_of_nonneg_right hl hy.le
    _ ≤ B^2 * (D * (r/R)^q * v)^2 * x * y := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le hd 2) (sq_nonneg B)) hx.le) hy.le
    _ = B^2 * D^2 * ((r/R)^q)^2 * x * (v^2 * y) := by ring
    _ ≤ B^2 * D^2 * ((r/R)^q)^2 * x * (C^2 * R^3) :=
      mul_le_mul_of_nonneg_left hh' (by positivity)
    _ = _ := by
      have hp := div_pos hR hr
      rw [Real.rpow_sub hp, Real.rpow_ofNat, mul_comm (2:ℝ) q,
        Real.rpow_mul hp.le, Real.rpow_two, show r/R = (R/r)⁻¹ by rw [inv_div],
        Real.inv_rpow hp.le]
      field_simp

theorem upper_of_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) {q : ℝ} (hq : 0 ≤ q) (hq' : q < Δ) :
    ∃ L : ℝ, 0 < L ∧ ∀ r R : ℕ, 1 ≤ r → r ≤ R →
      boxSum ν R / boxSum ν r ≤ L * ((R:ℝ)/r)^(3-2*q) := by
  obtain ⟨B,hB,hb⟩ := all_units hν hS h
  obtain ⟨C,hC,hc⟩ := Shell.unit_rms hν hS h
  obtain ⟨D,hD,hd⟩ := SmallWindow.width_unit_bound hν hS h hq hq'
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hc.and (tendsto_inverseWidth.eventually hd))
  let L := max (B^2 * D^2 * C^2) (boxSum ν N.val)
  refine ⟨L,lt_max_of_lt_left (by positivity),?_⟩
  intro r R hr hrR
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have hR' : (0:ℝ) < R := Nat.cast_pos.mpr (by omega)
  by_cases hRN : N.val ≤ R
  · let R' : ℕ+ := ⟨R,by omega⟩
    let r' : ℕ+ := ⟨r,hr⟩
    obtain ⟨hc',hd'⟩ := hN R' hRN
    have he : (inverseWidth R').val * (r'.val:ℝ) = (r:ℝ)/R := inv_mul_eq_div _ _
    have ha := hd' r' (he.trans_le ((div_le_one hR').mpr (Nat.cast_le.mpr hrR)))
    rw [he] at ha
    refine (compare_upper hr' hR' (Threshold.boxSum_pos hν r) (Threshold.boxSum_pos hν R)
      (z (inverseWidth r')).property (z (inverseWidth R')).property
      (hb r') hc' ha).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hv := Threshold.boxSum_pos hν R
    have hRN' : R ≤ N.val := by omega
    have ht := Real.one_le_rpow ((one_le_div hr').mpr (Nat.cast_le.mpr hrR))
      (show 0 ≤ 3-2*q by linarith only [hq',h.upper])
    have hL : boxSum ν R ≤ L :=
      (Threshold.boxSum_mono hν hRN').trans (le_max_right _ _)
    exact (div_le_self hv.le (Threshold.one_le_boxSum hν _)).trans
      (hL.trans (le_mul_of_one_le_right (hv.le.trans hL) ht))

/-- The two exponent margins can be chosen simultaneously at all
pairs of radii, including the first lattice scale. -/
theorem both_of_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    ∃ η B C : ℝ, 0 < η ∧ η ≤ 1/8 ∧ 0 < B ∧ 0 < C ∧
      (∀ R, Charge.Regular (boxSum ν) (3/2+η) B R) ∧
      ∀ r R : ℕ, 1 ≤ r → r ≤ R → boxSum ν R / boxSum ν r ≤ C * ((R:ℝ)/r)^(2-η) := by
  let η := min (3/4-Δ) (Δ-1/2)
  have hη : 0 < η := lt_min (sub_pos.mpr h.upper) (sub_pos.mpr h.lower)
  have hl : η ≤ 3/4 - Δ := min_le_left _ _
  have hu : η ≤ Δ - 1/2 := min_le_right _ _
  obtain ⟨B,hB,hb⟩ := regular_of_limit hν hS h (p := 3/2-η)
    (by linarith only [hl,h.upper]) (by linarith only [hη])
  obtain ⟨C,hC,hc⟩ := upper_of_limit hν hS h (q := (1+η)/2)
    (by positivity) (by linarith only [hu,h.lower])
  rw [show 3 - (3/2 - η) = 3/2 + η by ring] at hb
  rw [show 3 - 2 * ((1+η)/2) = 2 - η by ring] at hc
  exact ⟨η,B,C,hη,by linarith only [hl,hu],hB,hC,hb,hc⟩

theorem axial_of_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    ∃ η c C : ℝ, 0 < η ∧ η ≤ 1/8 ∧ 0 < c ∧ 0 < C ∧
      ∀ r R : ℕ, 1 ≤ r → r ≤ R →
        c * ((R : ℝ)/r)^(1+η) * Threshold.axial ν R ≤ Threshold.axial ν r ∧
        Threshold.axial ν r ≤ C * ((R : ℝ)/r)^(3/2-η) * Threshold.axial ν R := by
  obtain ⟨η,A,B,hη,hη',hA,hB,hl,hu⟩ := both_of_limit hν hS h
  obtain ⟨c,C,hc,hC,hx⟩ := Scaling.Record.Axis.axial_powers hν
    (by linarith only [hη] : 1 ≤ 3/2+η) hA hB hl hu
  rw [show 3-(2-η) = 1+η by ring, show 3-(3/2+η) = 3/2-η by ring] at hx
  exact ⟨η,c,C,hη,hη',hc,hC,hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement
end
