module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Restrict
import Mathlib.Tactic.Ring

/-! Cancel the record-specific denominator before comparing readings. The only remaining scalar is the common positive reference root for this mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {k j d : ℕ} {r C₀ δ y H : ℝ} {v : Direction}

open Critical Reference
open Survey (Index sites included Record Output singleDraw)
open Meet.Erase (inputs rows)
open Meet.Reading (project)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Profile (Panel base unitSeries)

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : ℕ} (K : Channel (width b) A) (Y : Signal.Mark → ℕ × Finset Site)
    (m : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X) (s : ℕ) (n : ℤ) (x : X)
    (a : Signal.Mark) (w : List Signal.Mark) {S : Finset Site}
local notation "V" => Survey.support K Y a
local notation "G" => Profile.test U s n
local notation "P" => Survey.panel K Y m w
local notation "R" => fun i : Index w => Y (w.get i)

open Meet.Mixing (mean)


def normalizer : Direction :=
  let g := G (pair K Y m a)
  (referenceRoot (unitSeries g x))⁻¹ * C (√(base g))⁻¹

theorem raw_cancel (o : Entry.Output A (Y a))
    (h : base (G (marginal K Y a o)) ≠ 0) :
    G (marginal K Y a o) x * raw K Y m U s n x a o =
      G (marked K Y m a o) x * normalizer K Y m U s n x a := by
  let f := marginal K Y a o
  let g := pair K Y m a
  let z := marked K Y m a o
  let D := referenceRoot (unitSeries (G g) x)
  let L := unitSeries (G f) x * D
  have hd : constantCoeff D ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact (referenceRoot_unit (Profile.unit_zero (Profile.test_graded U s n g) x)).trans_ne one_ne_zero
  have hl : constantCoeff L = 1 := by
    unfold L D
    rw [map_mul,← coeff_zero_eq_constantCoeff_apply,
      ← coeff_zero_eq_constantCoeff_apply,Profile.unit_zero (Profile.test_graded U s n f),
      referenceRoot_unit (Profile.unit_zero (Profile.test_graded U s n g) _),one_mul]
  have hu : L * raw K Y m U s n x a o =
      C ((base (G f) * Real.sqrt (base (G g)))⁻¹) * G z x := by
    change L * (L⁻¹ * _) = _
    rw [← mul_assoc,PowerSeries.mul_inv_cancel L (hl.trans_ne one_ne_zero),one_mul]
  have he : C (base (G f)) * unitSeries (G f) x = G f x := by
    rw [unitSeries,ite_eq_right h,← mul_assoc,← map_mul,mul_inv_cancel₀ h,map_one,one_mul]
  calc
    _ = D⁻¹ * (C (base (G f)) * (L * raw K Y m U s n x a o)) := by
      rw [show D⁻¹ * (C (base (G f)) * (L * raw K Y m U s n x a o)) =
          (C (base (G f)) * unitSeries (G f) x) * (D * D⁻¹) *
          raw K Y m U s n x a o by unfold L; ring,
        he,PowerSeries.mul_inv_cancel D hd,mul_one]
    _ = _ := by
      rw [hu,← mul_assoc (C _),← map_mul,mul_inv,mul_inv_cancel_left₀ h]
      change D⁻¹ * _ = G z x * (D⁻¹ * _)
      ring

theorem normalizer_zero :
    coeff 0 (normalizer K Y m U s n x a) = (√(base (G (pair K Y m a))))⁻¹ := by
  let g := pair K Y m a
  let D := referenceRoot (unitSeries (G g) x)
  have he : constantCoeff D = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact referenceRoot_unit (Profile.unit_zero (Profile.test_graded U s n g) x)
  have hu : D * normalizer K Y m U s n x a = C (√(base (G g)))⁻¹ := by
    change D * (D⁻¹ * _) = _
    rw [← mul_assoc,PowerSeries.mul_inv_cancel D (he.trans_ne one_ne_zero),one_mul]
  have hh := congrArg (constantCoeff : Direction →+* ℝ) hu
  rw [map_mul,he,one_mul,constantCoeff_C] at hh
  rw [coeff_zero_eq_constantCoeff_apply]
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf
end
