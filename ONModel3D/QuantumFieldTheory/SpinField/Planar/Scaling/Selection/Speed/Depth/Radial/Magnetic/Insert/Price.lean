module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Insert.Physical

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Insert

open Critical NonGaussian Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Letter Letter.Period Letter.Packet.Field Module MvPowerSeries Measured
open Meet.Restart.Layer (unitTest)
open UniqueCFT.Rigidity.Arc (Jet QuotientRing RealJet)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read)
open scoped Classical Matrix

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A} (s : Low.Setup v r)
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)

variable (w : Neutral s)

abbrev Root (A : Type) (r : ℕ) := Letter.Pattern A ⊕ (Fin r × Fin r)

def first : Root A r → Row v r :=
  Sum.elim (event v r) fun ij => periodRow s a (response s w) w.increment ij.1 ij.2

def value (z : Root A r) (l : List (Fin r)) : ℝ :=
  seed s (l.foldl (direction s a (response s w)) (first s a w z))

private def addIndex (x : Root A r × List (Fin r)) (i : Fin r) := (x.1,x.2 ++ [i])

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
private theorem addIndex_all (z : Root A r) (u l : List (Fin r)) :
    l.foldl addIndex (z,u) = (z,u ++ l) := by
  induction l generalizing u with
  | nil => simp
  | cons i l ih => rw [List.foldl_cons,addIndex,ih,List.append_assoc,List.singleton_append]

variable {W : ℝ → Root A r → List (Fin r) → ℝ} {C : ℝ}

/-- Only the readings reached by insertion are charged. Arbitrary
formal tests need no growth hypothesis. -/
theorem one_loss (hC : 0 < C)
    (hD : ∀ u t, 0 ≤ u → u < t → t ≤ 1 → ∀ z l i, W t z (l ++ [i]) ≤ C/(t-u) * W u z l)
    (hW : ∀ t, 0 ≤ t → t ≤ 1 → ∀ z l, ‖value s a w z l‖ ≤ W t z l)
    (hM : ∀ i j, W 0 (.inr (i,j)) [] ≤ C) :
    Selection.Scale.OneLoss (mark s a (response s w) w.increment) := by
  let f := fun x : Root A r × List (Fin r) => value s a w x.1 x.2
  let g := fun i j : Fin r => ((Sum.inr (i,j),[]) : Root A r × List (Fin r))
  have he : Mark.observe addIndex f g = mark s a (response s w) w.increment := by
    unfold mark Mark.observe
    congr 1
    funext i j l
    unfold g
    rw [addIndex_all,List.nil_append]
    rfl
  rw [← he]
  exact Mark.one_loss addIndex f g (W := fun t x => W t x.1 x.2) hC
    (fun _ _ hu ht hv x i => hD _ _ hu ht hv x.1 x.2 i)
    (fun _ hu ht x => hW _ hu ht x.1 x.2) hM

theorem value_letter (x : Letter.Pattern A) (l : List (Fin r)) :
    constantCoeff (reading s a (follow (direction s a (response s w)) (x,l))) =
      value s a w (.inl x) l := by
  let X := follow (direction s a (response s w)) (x,l)
  have h := residue s a 0 (expectation s X)
  rw [specialize_read,Separated.residue_project,QuotientRing.residue_read] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Insert
end
