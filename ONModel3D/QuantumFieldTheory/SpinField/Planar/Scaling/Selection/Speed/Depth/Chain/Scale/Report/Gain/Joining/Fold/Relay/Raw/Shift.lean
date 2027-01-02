module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Raw.Fine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Compare.Total

/-! Translation of the original fine letters keeps the same
unshifted reciprocal factors. In particular one can move the
entire template before applying the insertion functional. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Raw

open Critical Finset WordJet PowerSeries Reference Network
open Network.Flow.Mark (Book)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Compare (fine)
open Exchange.Lift (view)
open scoped Classical

variable {A X κ : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N j B n i : ℕ} {p : Site} {R ρ r : Spacing} {K : Channel (width m) A}
    {F : Flow.Frame κ} {b : Book κ} {ε₀ ε : ℝ}

theorem shift (h₀ : Layout.Context K N j B n 0 R ρ F b ε₀ r)
    (h : Layout.Context K N j B n p R ρ F b ε r) (hi : i ≤ n)
    (z : κ) (lab : Fin 2 → A → ℝ) (E : ℤ → Expansion ℕ A X)
    (s : ℕ) (x : X) (y : Site → A) :
    Compare.raw b z (fun w => fine h₀ hi z w lab E s x)
        (view (Layout.domain m j) (fun a => y (p+a))) =
      Compare.raw b z (fun w => fine h hi z w lab E s x) (view (Layout.domain m j) y) := by
  simp only [Compare.raw,Compare.combine,Finset.sum_apply,Pi.mul_apply]
  refine sum_congr rfl fun w _ => ?_
  rw [fine_eq h₀ hi z w lab E s x,fine_eq h hi z w lab E s x]
  simp only [zero_add]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Raw
