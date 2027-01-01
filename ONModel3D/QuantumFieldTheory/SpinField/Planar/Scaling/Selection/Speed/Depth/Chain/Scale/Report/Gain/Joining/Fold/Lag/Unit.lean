module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Stem

/-! Normalize each raw mark by its own measured two-point series. The constant
term and the inverse formal root come from the same unconditioned pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag

open Reference Finset PowerSeries WordJet
open Survey (Index)
open Profile (base unitSeries)
open Meet.Mixing (mean)
open scoped Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (m : Fin 2 → A → ℝ) (U : ℤ → Reference.Expansion ℕ A X) (s j : ℕ)
    (w : List Signal.Mark)

def reciprocal (p : X → Direction) (x : X) : Direction :=
  C (Real.sqrt (base p))⁻¹ * (referenceRoot (unitSeries p x))⁻¹

theorem reciprocal_graded {p : X → Direction} (hp : Arm.Graded p) : Arm.Graded (reciprocal p) :=
  (Arm.Graded.constant _).mul ((Profile.unit_graded hp).root (Profile.unit_zero hp)).inv

theorem reciprocal_zero {p : X → Direction} (hp : Arm.Graded p) (x : X) :
    constantCoeff (reciprocal p x) = (Real.sqrt (base p))⁻¹ := by
  rw [reciprocal,map_mul,constantCoeff_C,constantCoeff_inv,
    ← coeff_zero_eq_constantCoeff_apply,referenceRoot_unit (Profile.unit_zero hp x),inv_one,mul_one]

def normalize (x : X) :=
  ∏ i : Index w,
    reciprocal (Profile.test U s (-(j:ℤ)) (pairTest m (w.get i).2.1)) x

theorem normalize_graded : Arm.Graded (normalize m U s j w) :=
  Arm.Graded.prod fun _ _ => reciprocal_graded (Profile.test_graded _ _ _ _)

variable [MeasurableSpace A] {q : Letters A}

def units (q : Letters A) :=
  ∏ i : Index w, (Real.sqrt (mean q (pairSites (w.get i).2.1) (pairTest m (w.get i).2.1)))⁻¹

theorem normalize_zero (he : ∀ S, base ∘ Profile.test U s (-(j:ℤ)) (S := S) = mean q S)
    (x : X) : constantCoeff (normalize m U s j w x) = units m w q := by
  rw [normalize,map_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [reciprocal_zero (Profile.test_graded _ _ _ _),← he]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag
end
