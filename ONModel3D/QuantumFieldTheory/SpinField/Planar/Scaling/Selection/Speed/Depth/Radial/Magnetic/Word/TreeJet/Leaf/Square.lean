module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Divisor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The squared inverse normalizer cancels its own reference pair, in the same expansion before taking any limit. -/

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


theorem normalizer_square (h : 0 < base (G (pair K Y m a))) :
    G (pair K Y m a) x * (normalizer K Y m U s n x a * normalizer K Y m U s n x a) = 1 := by
  let g := G (pair K Y m a)
  let d := referenceRoot (unitSeries g x)
  let c := Real.sqrt (base g)
  have hp : 0 < base g := h
  have hc : 0 < c := Real.sqrt_pos.mpr hp
  have h₀ : coeff 0 (unitSeries g x) = 1 :=
    Profile.unit_zero (Profile.test_graded U s n _) x
  have hd : constantCoeff d ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact (referenceRoot_unit h₀).trans_ne one_ne_zero
  have hr : g x = C (c*c)*(d*d) := by
    unfold d c
    rw [Real.mul_self_sqrt hp.le,referenceRoot_square h₀,unitSeries,ite_eq_right hp.ne',
      ← mul_assoc,← map_mul,mul_inv_cancel₀ hp.ne',map_one,one_mul]
  have hu : (C c*d) * normalizer K Y m U s n x a = 1 := by
    change C c*d*(d⁻¹*C c⁻¹) = _
    rw [← mul_assoc,mul_assoc (C c),PowerSeries.mul_inv_cancel d hd,mul_one,← map_mul,
      mul_inv_cancel₀ hc.ne',map_one]
  change g x * _ = _
  rw [hr,map_mul]
  calc
    _ = (C c*d*normalizer K Y m U s n x a) * (C c*d*normalizer K Y m U s n x a) := by ring
    _ = 1 := by rw [hu,one_mul]

variable {U s n}
theorem pair_reference (hc : Consistent U s n) (i : Index w) :
    G (pair K Y m (w.get i)) = G (Survey.reference K Y m w i) :=
  hc (included K Y w i) _

theorem normalizer_index [MeasurableSpace A] {q : Letters A}
    (hc : Consistent U s n)
    (he : base ∘ Profile.test U s n (S := sites K Y w) = mean q (sites K Y w))
    (i : Index w) :
    coeff 0 (normalizer K Y m U s n x (w.get i)) =
      (√(mean q (sites K Y w) (Survey.reference K Y m w i)))⁻¹ := by
  rw [normalizer_zero,pair_reference K Y m w hc i,← he]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf
end
