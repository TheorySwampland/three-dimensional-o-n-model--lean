module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Magnetic.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Transfer

/-!
# Relative magnetic growth from the full weak limit

The strict bounds on the magnetic dimension leave room on both sides
of the dyadic slope. Transferring the same logarithmic error to all
integer radii gives a common margin for the two power bounds.
-/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth

open Critical Scaling NonGaussian MeasureTheory
open IntegerCharge.Growth.History (mass)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}

theorem growth (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : HasFullLimit ν S) :
    ∃ η L U : ℝ, 0 < η ∧ η ≤ 1/8 ∧ 0 < L ∧ 0 < U ∧
      (∀ n, Charge.Regular (boxSum ν) (3/2+η) L n) ∧
      ∀ i j : ℕ, 1 ≤ i → i ≤ j → boxSum ν j / boxSum ν i ≤ U * ((j:ℝ)/i)^(2-η) := by
  obtain ⟨z,μ,Δ,h⟩ := IntegerCharge.Exponent.exists_magnetic hν hS hf
  let η := min (3/4-Δ) (Δ-1/2)
  have hη : 0 < η := lt_min (sub_pos.mpr h.small) (sub_pos.mpr h.lower)
  have hl : η ≤ 3/4-Δ := min_le_left _ _
  have hu : η ≤ Δ-1/2 := min_le_right _ _
  have hη' : η ≤ 1/8 := by linarith only [hl,hu]
  obtain ⟨D,_,hd⟩ := h.mass η hη
  have hlo (i j : ℕ) (hij : i ≤ j) :
      (3/2+η)*((j:ℝ)-i)-D ≤ mass ν j - mass ν i := by
    have h₀ := mul_le_mul_of_nonneg_right hl
      (sub_nonneg.mpr (Nat.cast_le.mpr hij : (i:ℝ) ≤ j))
    linarith only [h₀,(abs_le.mp (hd i j hij)).1]
  have hup (i j : ℕ) (hij : i ≤ j) :
      mass ν j - mass ν i ≤ (2-η)*((j:ℝ)-i)+D := by
    have h₀ := mul_le_mul_of_nonneg_right hu
      (sub_nonneg.mpr (Nat.cast_le.mpr hij : (i:ℝ) ≤ j))
    linarith only [h₀,(abs_le.mp (hd i j hij)).2]
  obtain ⟨L,hL,hg⟩ := Record.Axis.lower_of_dyadic hν (by positivity) hlo
  obtain ⟨U,hU,hg'⟩ := Record.Axis.upper_of_dyadic hν (by linarith only [hη']) hup
  exact ⟨η,L,U,hη,hη',hL,hU,hg,hg'⟩

theorem regular (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : HasFullLimit ν S) :
    ∃ η L : ℝ, 0 < η ∧ 0 < L ∧ ∀ n, Charge.Regular (boxSum ν) (3/2+η) L n := by
  obtain ⟨η,L,_,hη,_,hL,_,hg,_⟩ := growth hν hS hf
  exact ⟨η,L,hη,hL,hg⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth
