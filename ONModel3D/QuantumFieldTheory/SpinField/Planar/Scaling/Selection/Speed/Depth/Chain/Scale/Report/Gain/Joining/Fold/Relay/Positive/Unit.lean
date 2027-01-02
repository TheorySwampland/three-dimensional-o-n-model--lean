module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Surface
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Square

/-! The inserted numerator and the ordinary leaf use the same
two-site reference. Both the signed inverse root and the scalar mass
therefore agree on every allowable reporting support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive

open Finset PowerSeries WordJet TreeJet Reference Real
open Meet.Mixing (mean)
open Survey (Index)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m j g d : ℕ} {K : Channel (width m) A}
    {U : ℤ → Expansion ℕ A X} {s : ℕ} {n : ℤ}
    {Y : Signal.Mark → ℕ × Finset Site} {mark : Fin 2 → A → ℝ}

def divisor (mark : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X)
    (s : ℕ) (n : ℤ) (x : X) (d : ℕ) :=
  Lag.reciprocal (Profile.test U s n (Lag.pairTest mark d)) x

theorem pair_eq (h : Consistent U s n)
    (K : Channel (width m) A) (Y : Signal.Mark → ℕ × Finset Site)
    (mark : Fin 2 → A → ℝ) (a : Signal.Mark) :
    Profile.test U s n (Leaf.pair K Y mark a) =
      Profile.test U s n (Lag.pairTest mark a.2.1) := by
  have hh : Lag.pairSites a.2.1 ⊆ Survey.support K Y a := by
    simp [Lag.pairSites,Survey.support]
  exact (h hh (Lag.pairTest mark a.2.1)).symm

theorem divisor_eq (h : Consistent U s n)
    (K : Channel (width m) A) (Y : Signal.Mark → ℕ × Finset Site)
    (mark : Fin 2 → A → ℝ) (x : X) (a : Signal.Mark) :
    Leaf.normalizer K Y mark U s n x a = divisor mark U s n x a.2.1 := by
  unfold Leaf.normalizer divisor Lag.reciprocal
  rw [pair_eq h,mul_comm]

variable [MeasurableSpace A] {q : Letters A}

def cash (mark : Fin 2 → A → ℝ) (q : Letters A) (d : ℕ) :=
  mean q (Lag.pairSites d) (Lag.pairTest mark d)

theorem measured_pair (h : Consistent U s n)
    (he : ∀ S, Profile.base ∘ Profile.test U s n (S := S) = mean q S)
    (K : Channel (width m) A) (Y : Signal.Mark → ℕ × Finset Site)
    (mark : Fin 2 → A → ℝ) (a : Signal.Mark) :
    Profile.base (Profile.test U s n (Leaf.pair K Y mark a)) = cash mark q a.2.1 := by
  rw [pair_eq h]
  exact congrFun (he _) _

theorem reference (h : Consistent U s n)
    (he : ∀ S, Profile.base ∘ Profile.test U s n (S := S) = mean q S)
    (K : Channel (width m) A) (g j : ℕ) (mark : Fin 2 → A → ℝ)
    (w : List Signal.Mark) (i : Index w) :
    Survey.referenceMass (K := K) (g := g) (H := Survey.thickness 4 j) mark w q i =
      cash mark q (w.get i).2.1 := by
  rw [← measured_pair h he K (Survey.shell m g (Survey.thickness 4 j))]
  rw [Leaf.pair_reference _ _ _ _ h]
  exact (congrFun (he _) _).symm

theorem divisor_zero (he : ∀ S, Profile.base ∘ Profile.test U s n (S := S) = mean q S)
    (mark : Fin 2 → A → ℝ) (x : X) (d : ℕ) :
    coeff 0 (divisor mark U s n x d) = (√(cash mark q d))⁻¹ := by
  rw [divisor,coeff_zero_eq_constantCoeff_apply,Lag.reciprocal_zero (Profile.test_graded U s n (Lag.pairTest mark d))]
  rw [cash,← he]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive
end
