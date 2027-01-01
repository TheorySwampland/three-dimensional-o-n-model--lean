module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Forecast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Evaluate the uncut coefficient at zero on its own cylinder without adding any positivity assumption. -/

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

theorem raw_zero [MeasurableSpace A] {q : Letters A}
    (he : base ∘ Profile.test U s n (S := V) = mean q (V)) (o : Entry.Output A (Y a)) :
    coeff 0 (raw K Y m U s n x a o) =
      mean q (V) (marked K Y m a o) /
        (mean q (V) (marginal K Y a o) * Real.sqrt (mean q (V) (pair K Y m a))) := by
  let f := marginal K Y a o
  let g := pair K Y m a
  let z := marked K Y m a o
  let L := unitSeries (G f) x * referenceRoot (unitSeries (G g) x)
  have hl : constantCoeff L = 1 := by
    unfold L
    rw [map_mul,← coeff_zero_eq_constantCoeff_apply,
      ← coeff_zero_eq_constantCoeff_apply,Profile.unit_zero (Profile.test_graded U s n f),
      referenceRoot_unit (Profile.unit_zero (Profile.test_graded U s n g) _),one_mul]
  have hu : L * raw K Y m U s n x a o =
      C ((base (G f) * Real.sqrt (base (G g)))⁻¹) * G z x := by
    change L * (L⁻¹ * _) = _
    rw [← mul_assoc,PowerSeries.mul_inv_cancel L (hl.trans_ne one_ne_zero),one_mul]
  have hz : coeff 0 (G z x) = base (G z) := by rw [base,Profile.test_zero,Profile.test_zero]
  have ht := congrArg (coeff 0) hu
  rw [coeff_zero_eq_constantCoeff_apply,map_mul,hl,one_mul,← coeff_zero_eq_constantCoeff_apply,
    coeff_C_mul,hz] at ht
  rw [ht,← he,div_eq_mul_inv,mul_comm]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf
end
