module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Field.Cut.Statement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Construction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Commutator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Scale.Allowance


/-! A single change of exterior conditional means turns all original centered readings into tests of the short local potential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Field.Survey

open Filter Finset Real Reference Meet
open Meet.Taylor (table)
open Shift.Scale (Bounded radius panel factor)
open Recovery.Letter (Word)
open Actual.Update (Layers)
open Word.Survey (Sheet innerSheet)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
open PowerSeries WordJet
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p : ℕ → ℤ → Letters A} {U : ℤ → Reference.Expansion ℕ A X}
    {l g : Filter ℕ} {a w J : ℕ → ℝ} {T : ℕ → ℕ}
    {s n N k B j r : ℕ} {i : ℤ} {x : X}
    {H : ℕ → Layers A} {D L E M : ℝ}

open WordJet.Shield (density)

variable {q : Letters A} {hq : ∀ S y, 0 < entries q S y}
    {V : Reference.Expansion ℕ A X}

set_option maxHeartbeats 900000 in
theorem restore (h : Cut.Fits q hq k N n H D E)
    (hv : BoundedJet (table q hq (box (4*N))) k 2 L (relative q V s x (box (4*N))))
    (hf : ∀ j ≤ k, ∀ f : Word A (2*N) → ℝ, (∀ y, |f y| ≤ 1) →
      |coeff j (Ancestor.reading (table q hq (box (4*N))) (relative q V s x (box (4*N)))
        (centeredTest (table q hq (box (4*N))) (curtain N) (Marginal.weight H (4*N))
          (fun y => C (f (innerSheet N y)))))| ≤ M) :
    CenteredTests q V s x k N (M+L*E) (Cut.term H N n) := by
  intro d hd f ht g'
  let U' := relative q V s x (box (4*N))
  let P := table q hq (box (4*N))
  let W := Marginal.weight H (4*N)
  let G := density univ (Cut.term H N n)
  let c := curtain N (A := A)
  have hh := h.2.2.2 (fun y => f (innerSheet N y)) (fun _ => ht _)
  have he : |coeff d (Ancestor.reading P U' (conditional P.mass c W g')) -
      coeff d (Ancestor.reading P U' (conditional P.mass c G g'))| ≤ L*E :=
    reading_difference hd hv hh
  have hu : |coeff d (Ancestor.reading P U' g') -
      coeff d (Ancestor.reading P U' (conditional P.mass c W g'))| ≤ M := by
    rw [← map_sub,← reading_sub]
    exact hf d hd f ht
  change |coeff d (Ancestor.reading P U' (centeredTest P c G g'))| ≤ _
  unfold centeredTest
  rw [reading_sub,map_sub]
  exact (abs_sub_le _ _ _).trans (add_le_add hu he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Field.Survey
end
