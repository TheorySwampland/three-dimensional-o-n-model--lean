module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Column

/-! The outer row at every lag uses a single profile, trajectory and
expansion. At degree zero it is a centered finite-letter measurement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag

open Critical Filter Reference PowerSeries WordJet
open Meet.Reading (positive Hilbert)
open Meet.Resolvent (Sequence)
open Actual Potential
open Selection.Letter.Packet.Field (Model)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open scoped Classical

variable {A X I : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [Fintype I] [FiniteDimensional ℝ X] {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g : Filter ℕ} {w : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {p : Potential.Profile v g w Z D hκ r f S χ} {B : OrthonormalBasis I ℝ X}
    (d : Directions p B) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × (E →L[ℝ] ℝ))))
    (U : ℤ → Reference.Expansion ℕ A X) (mark : Fin 2 → A → ℝ) (s j : ℕ)
    (z : List Signal.Mark)

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

local notation "t" => move (-(j:ℤ)) s
local notation "h" => positive (p.lower t (p.R t)) hκ
local notation "P" => Window.direction R (fun _ => -(j:ℤ)) s

def inserted (x y : X) : Direction :=
  insertMarked mark U s j z (charge d R s j) x y

theorem inserted_grade (y : X) : Arm.Graded (fun x => inserted d R U mark s j z x y) :=
  inserted_graded mark U s j z y (charge_graded d R s j y)

theorem inserted_zero
    (he : ∀ T a, Selection.Path.origin (U (-(j:ℤ)) T a s) = entries (Z t) T a) (x y : X) :
    coeff 0 (inserted d R U mark s j z x y) =
      covariance mark j z (Z t)
        (Potential.Center.observe h (j^2) (d.field t 0 0 (p.R t) (P 1 (fun _ => y)))) *
      units mark z (Z t) := by
  rw [coeff_zero_eq_constantCoeff_apply,inserted,insertMarked_zero mark U s j z he]
  simp only [charge_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag
end
