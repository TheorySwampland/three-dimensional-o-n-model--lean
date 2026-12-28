module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Wire
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Restrict
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Comparison

/-! A common axial lower bound for all rows of a mass window. The
weak-end estimates give it at every radius, with constants depending
on the window. A positive history can also be used at large radii. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Critical StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open NonGaussian (betaChi)
open NonGaussian.Threshold (boxDensity)

variable {D c p A β : ℝ} {j : ℕ}

def Density (D c : ℝ) : Prop :=
  ∀ β ∈ Set.Icc (betaChi / 2) betaChi, ∀ s : ℕ, 1 ≤ s → (s : ℝ) * m β ≤ D →
    c * boxDensity (XY.freeState β) s ≤ axial (XY.freeState β) s

/-- Dividing out the two copies of the weak-end weight leaves
exactly the density of the initial box in the same temperature row. -/
theorem Wire.Input.density (h : Wire.Input) (D : ℝ) :
    ∃ c > (0 : ℝ), Density D c := by
  have hc := h.pos
  have hK := h.bound
  let A := h.K^2 * (21^3 * 7^3)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨h.c * Real.exp (-(40*D)) / A, by positivity, fun β hb s hs hm => ?_⟩
  have hβ := in_band hb
  have hx := positive hβ s
  have hs' : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have hu := (h.sum hb hs).trans
    (mul_le_mul_of_nonneg_left (Wire.sum_le hβ hs) (sq_nonneg _))
  have hweight : Wire.weight β s ^ 2 = (s : ℝ)^3 * X β s :=
    Real.sq_sqrt (by positivity)
  rw [hweight] at hu
  refine le_trans ?_ ((free_regular hβ).axial_antitone (Nat.le_mul_of_pos_left s
    (show 0 < 20 by decide)))
  apply le_of_mul_le_mul_left _ (show 0 < A * (s : ℝ)^6 by positivity)
  calc
    _ = h.c * Real.exp (-(40*D)) * ((s : ℝ)^3 * X β s) := by
      change A * (s : ℝ)^6 * (_ * (X β s / (s : ℝ)^3)) = _
      field_simp
    _ ≤ h.c * Real.exp (-(40 * (s : ℝ)) * m β) * ((s : ℝ)^3 * X β s) := by
      gcongr
      linarith only [hm]
    _ ≤ _ := hu.trans_eq (by unfold A; ring)

/-- Every dyadic outer endpoint has the advertised history at all
integer inner radii. This needs no comparison beyond the endpoint. -/
theorem Lower.regular (hl : Lower D p A) (hp : 0 ≤ p)
    (hb : β ∈ Set.Icc (betaChi / 2) betaChi) (hw : (2 : ℝ)^j * m β ≤ D) :
    NonGaussian.Charge.Regular (X β) p ((2 : ℝ)^(A+p)) (2^j) := by
  apply NonGaussian.Qualification.regular_of_log (positive (in_band hb)) (mono (in_band hb)) hp
  intro i hi
  linarith only [hl β hb i j hi hw]

theorem Lower.axial (hl : Lower D p A) (hp : 1 ≤ p) :
    ∃ N : ℕ, ∃ d > (0 : ℝ), ∀ β ∈ Set.Icc (betaChi / 2) betaChi, ∀ j : ℕ, N ≤ 2^j →
      (2 : ℝ)^j * m β ≤ D → d * boxDensity (XY.freeState β) (2^j) ≤
        axial (XY.freeState β) (2^j) := by
  obtain ⟨N,d,_,hd,he⟩ := Record.Axis.restricted_lower hp
    (show 0 < (2 : ℝ)^(A+p) by positivity)
  exact ⟨N,d,hd,fun _ hb _ hj hw => he (free_regular (in_band hb)) hj
    (hl.regular (zero_le_one.trans hp) hb hw)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
