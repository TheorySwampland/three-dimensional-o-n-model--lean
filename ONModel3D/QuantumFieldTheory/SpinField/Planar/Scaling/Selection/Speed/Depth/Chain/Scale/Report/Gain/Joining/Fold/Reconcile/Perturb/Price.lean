module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Perturb.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Rebase.Short
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Rebase.Price
import Mathlib.Tactic.Ring

/-! At each fixed degree split the allowed cost between the measured words and the substitution of the moving argument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Perturb

open Network Real Filter Finset WordJet PowerSeries
open Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready Margin)
open Contact (Words Initial Valid Controlled Realization fill code)
open Cut.Program (gain gain_one)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ}
    {b : Book κ} {t : F.Tone} {r : Realization b t} {f g : Words t → Direction}
    {j k L : ℕ} {K A B H M δ c σ ε : ℝ}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {p : ℕ → ℕ → List Signal.Mark → X → Direction}
    {s : ℕ} {x : X} {T : FormalMultilinearSeries ℝ X X}
    {l : Filter ℕ} {P : ℕ → ℝ} {N : ℕ → ℕ} {D : ℝ} {R : ℕ → F.Tone → ℝ}

open Rebase (price probeAt)
open Contact (probe fraction)
open Meet.Weight (start)

def allowance (k : ℕ) (σ : ℝ) := fraction k (σ/2)/2

theorem allowance_pos (k : ℕ) (hσ : 0 < σ) : 0 < allowance k σ :=
  half_pos (Contact.fraction_pos _ (half_pos hσ))

omit [Fintype κ] [DecidableEq κ] in
theorem priced (hK : 1 ≤ K) (hM : 1 ≤ M)
    (h : ∀ y, ‖y‖ ≤ 1 →
      Controlled t ε j k (probe b p s j t y) K (M*exp (allowance k σ*j)))
    (ht : price T k ≤ exp (allowance k σ*j)) (hx : ‖x‖ ≤ 1) :
    Controlled t ε j k (probeAt b p s j t T x) K (M*exp (fraction k (σ/2)*j)) := by
  intro w hw
  have hp := mul_nonneg (mul_nonneg (zero_le_one.trans hM)
    (exp_pos (allowance k σ*j)).le) (pow_nonneg (zero_le_one.trans hK) (w.card+1))
  refine (Rebase.bound (f := fun y => probe b p s j t y w) T hp
    (fun y hy => h y hy w hw) hx).trans ((mul_le_mul_of_nonneg_right ht hp).trans_eq ?_)
  rw [show fraction k (σ/2)*j = allowance k σ*j + allowance k σ*j by unfold allowance; ring,
    exp_add]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Perturb
end
