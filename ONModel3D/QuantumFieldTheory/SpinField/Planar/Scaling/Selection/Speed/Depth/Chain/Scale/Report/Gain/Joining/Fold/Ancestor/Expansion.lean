module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Detection.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Outside
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Refining the observed box on a moving row preserves every homogeneous coefficient, including its original law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

open Reference Meet Meet.Reading
open Meet.Detection (signal)
open Meet.Posterior (Base)
open Meet.Resolvent (Sequence)

variable {A E X : Type} [Fintype A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S T : Finset Site} (B : Reading.Tests A E)
    (b : Base ℕ X (E →L[ℝ] ℝ)) (r : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × (E →L[ℝ] ℝ))))

theorem expansion (i : ℤ) (s d : ℕ) (v : Fin d → X) (S : Finset Site) (f : (↥S → A) → ℝ) :
    (∑ y, f y * B.cylinders.words b r i S y s d v) =
      signal b r i s d v (B.expand S f) := by
  rw [Tests.expand,map_sum]
  refine sum_congr rfl fun y _ => ?_
  change f y * signal b r i s d v (B.word S y) = _
  rw [map_smul,smul_eq_mul]

theorem marginal (i : ℤ) (s d : ℕ) (v : Fin d → X) (h : S ⊆ T) (f : (↥S → A) → ℝ) :
    (∑ y, f y * B.cylinders.words b r i S y s d v) =
      ∑ y, f (Meet.Reading.project h y) * B.cylinders.words b r i T y s d v := by
  rw [expansion,B.expand_refine h f]
  exact (expansion B b r i s d v T (f ∘ Meet.Reading.project h)).symm

variable [MeasurableSpace A] {q : Letters A}

def relative (q : Letters A) (U : Reference.Expansion ℕ A X) (s : ℕ) (x : X)
    (S : Finset Site) (w : ↥S → A) : Direction :=
  PowerSeries.mk fun d => U S w s d (fun _ => x) / entries q S w

omit [Fintype A] in
theorem relative_coeff (q : Letters A) (U : Reference.Expansion ℕ A X) (s : ℕ) (x : X)
    (S : Finset Site) (w : ↥S → A) (d : ℕ) :
    coeff d (relative q U s x S w) = U S w s d (fun _ => x) / entries q S w :=
  coeff_mk _ _

omit [Fintype A] in
theorem relative_one (U : Reference.Expansion ℕ A X) (s : ℕ) (x : X)
    (hq : ∀ w, 0 < entries q S w)
    (h₀ : ∀ w, U S w s 0 (fun _ => x) = entries q S w) (w : ↥S → A) :
    constantCoeff (relative q U s x S w) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply,relative_coeff,h₀,div_self (hq w).ne']

theorem read_full (i : ℤ) (s d : ℕ) (x : X) (h : S ⊆ T)
    (hq : ∀ w, 0 < entries q T w) (f : (↥S → A) → ℝ) :
    ∑ y, f y * B.cylinders.words b r i S y s d (fun _ => x) =
      ∑ y, entries q T y * f (Meet.Reading.project h y) *
        coeff d (relative q (B.cylinders.words b r i) s x T y) := by
  rw [marginal B b r i s d _ h]
  refine sum_congr rfl fun y _ => ?_
  rw [relative_coeff,mul_comm (entries q T y),mul_assoc,
    mul_div_cancel₀ _ (hq y).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
