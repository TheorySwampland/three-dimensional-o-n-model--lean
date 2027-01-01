module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Pull
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Direction.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Shift

/-! Recover a local insertion at the shifted visit. Both its field and its
direction are evaluated at the center of the actual profile at that visit. -/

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
    [Fintype I] {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g : Filter ℕ} {w : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {p : Potential.Profile v g w Z D hκ r f S χ} {B : OrthonormalBasis I ℝ X}
    (d : Directions p B) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × (E →L[ℝ] ℝ))))
    (s j : ℕ)

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

local notation "t" => move (-(j:ℤ)) s
local notation "h" => positive (p.lower t (p.R t)) hκ
local notation "P" => Window.direction R (fun _ => -(j:ℤ)) s

def testField (a : Recovery.Letter.Word A (j^2)) (x : X) (n : ℕ) : X →ₗ[ℝ] ℝ :=
  (LinearMap.proj a).comp ((Potential.Center.observe h (j^2)).comp (d.field t x n (p.R t)))

def fieldSeries (a : Recovery.Letter.Word A (j^2)) (u : I) (x : X) : Direction :=
  PowerSeries.mk fun n => testField d s j a x n (B u)

variable [FiniteDimensional ℝ X]

theorem field_graded (a : Recovery.Letter.Word A (j^2)) (u : I) :
    Arm.Graded (fieldSeries d s j a u) := by
  intro n
  have hf := ((d.grade t n (p.R t) (B u)).1.map
    ((LinearMap.proj a).comp (Potential.Center.observe h (j^2)))).scalar (Arm.sample X n)
  obtain ⟨L,hL⟩ := hf
  refine ⟨L,fun x => ?_⟩
  rw [fieldSeries,coeff_mk,hL]
  rfl

def charge (x y : X) (a : Recovery.Letter.Word A (j^2)) : Direction :=
  pull B.toBasis P (fieldSeries d s j a) x y

theorem charge_graded (y : X) (a : Recovery.Letter.Word A (j^2)) :
    Arm.Graded (fun x => charge d R s j x y a) :=
  pull_graded B.toBasis P (fieldSeries d s j a) y

theorem charge_zero (x y : X) (a : Recovery.Letter.Word A (j^2)) :
    constantCoeff (charge d R s j x y a) =
      Potential.Center.observe h (j^2) (d.field t 0 0 (p.R t) (P 1 (fun _ => y))) a := by
  refine pull_linear B.toBasis P (fieldSeries d s j a) (field_graded d s j a)
    x y (testField d s j a 0 0) ?_
  intro i
  rw [← coeff_zero_eq_constantCoeff_apply,fieldSeries,coeff_mk]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag
end
