module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Reference.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Center

/-! For an internally invariant insertion, changing both colors preserves all retained coefficients, including the centered vacuum contribution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Axial

open Finset PowerSeries WordJet TreeJet Reference
open Recovery.Letter.Restart.Symmetry (Group3)
open Expense (Marked Same Invariant action)
open scoped Classical

def Fixed {A : Type} (β : Group3 →* Equiv.Perm A) (k : ℕ) {n : ℕ}
    (V : Recovery.Letter.Word A n → Direction) : Prop :=
  ∀ a : Group3, a.1 = 1 → ∀ y : Recovery.Letter.Word A n, Expense.Same k (V (β a ∘ y)) (V y)

variable {A Ω : Type} [Fintype A] [Fintype Ω] {S : Finset Site} {k : ℕ}
    {β : Group3 →* Equiv.Perm A} {mark : Fin 2 → A → ℝ}

theorem law_swap {Q : Model Ω} {e : Equiv.Perm Ω} (hQ : Invariant Q k e)
    {f g : Ω → Direction} (h : ∀ a, Same k (f (e a)) (g a)) :
    Same k (Q.law f) (Q.law g) := by
  intro i hi
  simp only [Model.law,map_sum]
  symm
  exact Fintype.sum_equiv e _ _ fun a => ((hQ a).mul (h a) i hi).symm

theorem center_swap (Q : Model Ω) {e : Equiv.Perm Ω}
    {V : Ω → Direction} (hv : ∀ a, Same k (V (e a)) (V a)) (a : Ω) :
    Same k (Relay.center Q V (e a)) (Relay.center Q V a) := by
  intro i hi
  simp only [Relay.center,map_sub]
  exact congrArg (· - coeff i (Q.law V))
    ((hv a).mul (show Same k (Q.law 1) (Q.law 1) from fun _ _ => rfl) i hi)

theorem recolor {Q : Model (↥S → A)} (hm : Marked β mark)
    (hQ : ∀ g : Group3, g.1 = 1 → Invariant Q k (action β S g))
    (u : Direction) (i : Fin 2) (z w : ↥S) {V : (↥S → A) → Direction}
    (hv : ∀ a, Same k (V (action β S (Exchange.Axis.swap i) a)) (V a)) :
    Same k (Q.law (point mark u i z * (point mark u i w * V)))
      (Q.law (point mark u 0 z * (point mark u 0 w * V))) := by
  refine law_swap (hQ (Exchange.Axis.swap i) rfl) fun a => ?_
  simp only [Pi.mul_apply,point_swap hm]
  exact Same.mul (fun _ _ => rfl) (Same.mul (fun _ _ => rfl) (hv a))

theorem same_error {u v : Direction} (h : Same k u v) (z : Direction) :
    testNorm k 1 (z-u) = testNorm k 1 (z-v) := by
  simp only [testNorm,radius_eq]
  refine sum_congr rfl fun i hi => ?_
  rw [map_sub (coeff i),map_sub (coeff i),h i (mem_range_succ_iff.mp hi)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Axial
end
