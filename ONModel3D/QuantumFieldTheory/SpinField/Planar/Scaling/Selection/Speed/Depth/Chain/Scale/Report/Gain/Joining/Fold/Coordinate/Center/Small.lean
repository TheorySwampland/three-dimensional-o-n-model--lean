module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Center.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Projects

/-! Keep the top-order physical potential fixed while testing all lower centered coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Center

open Finset Filter Real Reference Meet
open Meet.Weight (actual)
open Meet.Taylor (table)
open Shift.Scale (panel)
open Recovery.Letter (Word)
open Actual.Jet (Fields Laws)
open Meet.Reading (positive)
open WordJet
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {q : ℕ → ℕ → Letters A} {κ : ℝ} {hκ : 0 < κ} {hq : ∀ s i, Lower (q s i) κ}
    {Y : Fields X q} {R S : ℕ → ℕ} {F : Laws A X S} {k B r : ℕ}
    {l g : Filter ℕ} {a w J : ℕ → ℝ}

open PowerSeries
open Word.Survey (innerSheet)
open Actual.Update (Layers)

def Small (l : Filter ℕ) (a : ℕ → ℝ) (T : ℕ → ℕ)
    (p : ℕ → ℤ → Letters A) (hp : ∀ s i V y, 0 < entries (p s i) V y)
    (U : ℤ → Reference.Expansion ℕ A X) (H : ℕ → ℕ → ℤ → X → ℕ → Layers A) :=
  ∀ k B : ℕ, 1 ≤ B → ∀ M : ℕ, ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*window a s →
    i.natAbs ≤ T s → (i+1).natAbs ≤ T s → ∀ x : X, ‖x‖ ≤ 1 →
    let N := ⌈exp (B*window a s)⌉₊
    let P := table (p s i) (hp s i) (box (4*N))
    ∀ j ≤ k, ∀ f : Word A (2*N) → ℝ, (∀ y, |f y| ≤ 1) →
      |coeff j (Ancestor.reading P (relative (p s i) (U i) s x (box (4*N)))
        (centeredTest P (Ancestor.curtain N) (Marginal.weight (H k s i x) (4*N))
          (fun y => C (f (innerSheet N y)))))| ≤ a s^M

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Center
end
