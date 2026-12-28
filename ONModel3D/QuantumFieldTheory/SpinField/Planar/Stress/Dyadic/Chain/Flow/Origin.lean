module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Flow.Expected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Variation.Acceleration

/-!
# Ordered derivatives at the undisplaced table

The outer individual motion is applied at a different sensor from
the inner one. This keeps its single-sensor score and rate fixed.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain


open MeasureTheory Filter
open scoped Topology
namespace Flow

open Posterior

variable {Ω : Type} [MeasurableSpace Ω] {ν : ProbabilityMeasure Ω}


open QFTInfra.Foundation
open Variation

def Frozen (X : Curve ν) : Prop := ∀ t, X.val t = X.val 0

theorem Frozen.zero {X : Curve ν} (h : Frozen X) (t : ℝ) : X.vel t = 0 := by
  ext ω
  have he : (fun r => X.val r ω) = fun _ => X.val 0 ω :=
    funext fun r => congrFun (h r) ω
  have hd := X.diff t ω
  rw [he] at hd
  exact hd.unique (hasDerivAt_const _ _)

theorem Frozen.rest {X : Curve ν} (h : Frozen X) (t : ℝ) : X.acc t = 0 := by
  ext ω
  have he : (fun r => X.vel r ω) = fun _ => (0 : ℝ) :=
    funext fun r => congrFun (h.zero r) ω
  have hd := X.next t ω
  rw [he] at hd
  exact hd.unique (hasDerivAt_const _ _)

def secondValue (E : (Ω → ℝ) → ℝ) (A B R : Ω → ℝ) : ℝ :=
  E (A * B) - E A * E B + E R

def thirdValue (E : (Ω → ℝ) → ℝ) (A B C R T : Ω → ℝ) : ℝ :=
  E (A * B * C) - E (A * B) * E C - E (A * C) * E B - E (B * C) * E A +
    2 * E A * E B * E C + (E (R * C) - E R * E C) + (E (T * B) - E T * E B)

variable {I : Type} [Fintype I] {S : I → Curve ν} {X Y Z : Curve ν} {y : I → ℝ}

theorem pair_derivative (S : I → Curve ν) (y : I → ℝ) (X : Curve ν) :
    HasDerivAt (average S y X.toPath)
      (secondValue (posterior ν (table S 0) y)
        (X.val 0) ((scorePath S y).val 0) (X.vel 0)) 0 := by
  rw [secondValue, add_comm]
  exact average_derivative S y X.toPath 0

theorem reaction_value (S : I → Curve ν) (y : I → ℝ) (X Y Z : Curve ν) (t : ℝ) :
    reaction S y X Y Z t =
      secondValue (posterior ν (table S t) y) (X.val t) (Y.val t) (Z.val t) := by
  rw [secondValue, add_comm]
  rfl

theorem triple_derivative (S : I → Curve ν) (y : I → ℝ) (X : Curve ν)
    (hy : Frozen Y) (hz : Frozen Z) :
    HasDerivAt (reaction S y X Y Z)
      (thirdValue (posterior ν (table S 0) y)
        (X.val 0) (Y.val 0) ((scorePath S y).val 0) (Z.val 0) (X.vel 0)) 0 := by
  have hd := (pair_derivative S y Z).add
    ((pair_derivative S y (X.mul Y)).sub ((pair_derivative S y X).mul (pair_derivative S y Y)))
  have hx : (X.mul Y).val 0 = X.val 0 * Y.val 0 := rfl
  have hr : (X.mul Y).vel 0 = X.vel 0 * Y.val 0 := by
    change X.vel 0 * Y.val 0 + X.val 0 * Y.vel 0 = _
    rw [hy.zero 0, mul_zero, add_zero]
  have he : posterior ν (table S 0) y 0 = 0 := by simp [posterior]
  change HasDerivAt (reaction S y X Y Z) _ _ at hd
  rw [hx, hr, hy.zero 0, hz.zero 0] at hd
  convert hd using 1
  simp only [secondValue, thirdValue, average, he]
  ring

variable [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω]
    {x : I → Point 2} {A : I × Fin 2 → Ω → ℝ} {V : I → Label → Fin 2 → Ω → ℝ}
    {w : WindowData x A V}

theorem ordered_pair (U : Acceleration w) (ν : ProbabilityMeasure Ω) (y : I × Fin 2 → ℝ)
    (j : I) (a b : Label) :
    (U.ordered ν y).totalPair j a b =
      secondValue (posterior ν A y)
        (w.totalScore y (probe a)) (w.localScore y j (probe b)) (U.rate y j a b) := by
  rw [U.totalPair]
  rfl

theorem ordered_triple (U : Acceleration w) (ν : ProbabilityMeasure Ω) (y : I × Fin 2 → ℝ)
    (j k : I) (a b c : Label) :
    (U.ordered ν y).totalTriple j k a b c =
      thirdValue (posterior ν A y)
        (w.totalScore y (probe a)) (w.localScore y j (probe b)) (w.localScore y k (probe c))
        (U.rate y j a b) (U.rate y k a c) := by
  rw [U.totalTriple]
  rfl

end Flow

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
