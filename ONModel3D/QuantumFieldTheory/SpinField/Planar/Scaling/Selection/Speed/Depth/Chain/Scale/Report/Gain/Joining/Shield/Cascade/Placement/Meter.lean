module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Price.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Extend

/-! A price estimate for all functions of a finite antichain, pulled back to the original trial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement

open Critical MeasureTheory
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Reference (Reader)
open Shield.Lattice (axis_dist axis_mul)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (child)
open Stress.Fixed.Gap.Screen.Grid (mem_move_box)
open Letter.Packet.Field.Annulus (region beyond)
open Recovery.Strong.Magnetic (info)
open scoped Classical

local notation "Φ" => Field 2

variable {a r Δ : ℝ} {x : Point 2} {z j : Site} {m u : ℕ}
    {B : Type} [Fintype B] {W : Reader B}
open Frontier.Letter.Physical
open TreeLaw (fixedRows signals first live)
open Experiment.Reading (regroup)
open Thermal.Bond.Single (field)
open Recovery.Strong.Magnetic (info_mono)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Finset

attribute [local instance 2000] indexDecidable stopDecidable

variable {L : Experiment.Layout m} {A : Finset L.Index}
    {I : Type} {s : Spacing} {pos : I → Point 2} {R : I → Spacing}
    {h u₀ : I → ℕ} {z₀ : I → Site}
open Frontier.Letter
open Experiment.Reading (groupedReader)

variable [Nonempty B]
    {P : Reference.Sensor Φ B} {W₀ : Reader (Word B m)}
    {H : Word B m → Law B} {n i : ℕ}
open Equator.Rigid (normalizedLaw)
open Thermal.Bond.Single (preserves)
open Letter.Packet.Field
open Letter.Packet.Field.Plane (scales)
open Letter.Packet.Field.Annulus (move_zero move_add move_integral)
open Physical.Stationary (mean)

variable {Q : FieldLaw 2} (a₁ : Layout A s pos R h u₀ z₀)
open Filter StatisticalMechanics NonGaussian Carrier
open Stationary.Measured (Compared request slack allowance)
open Real (exp)
open scoped Topology

variable {Ω : Type} [MeasurableSpace Ω] {ν₀ : Measure Ω} {X : Ω → L.Index → B}
    {t χ V P₁ θ ε α γ : ℝ}

def Meter (ν₀ : Measure Ω) (X : Ω → L.Index → B)
    (P : Reference.Sensor Φ B) (μ : FieldLaw 2)
    (H : Word B m → Law B) (A : Finset L.Index) (γ χ V ε : ℝ) :=
  ∀ g : (↥A → B) → ℝ, (∀ y, g y ∈ Set.Icc (0:ℝ) 1) →
    Compared (∫ x, g (A.restrict (X x)) ∂ν₀) (mean P μ H A g) γ χ V ε

variable {U : Type} [Fintype U] [Nonempty U] {b : U → B}
    {M : Experiment.Layout m} {Z : Finset Site} {k : ℕ}

def observed (M : Experiment.Layout m) (b : U → B) (k : ℕ) (h u : I → ℕ) (z : I → Site)
    (i : I) (x : M.State B U) :=
  (shell (u i) (z i)).restrict (b ∘ M.atom (k+1+h i) x)

omit [Fintype B] [Fintype U] [Nonempty B] in
theorem Layout.observe (a : Layout A s pos R h u₀ z₀)
    (e : Experiment.Extends (Physical.Window.region L Z) M k) (b : U → B)
    (x : M.State B U) (i : I) (w : ↥(shell (u₀ i) (z₀ i))) :
    extract (L := Physical.Window.region L Z) b (e.project b x) (a.slot ⟨i,w⟩).val =
      observed M b k h u₀ z₀ i x w := by
  rw [a.placed]
  exact congrArg b (((Physical.Window.region L Z).atom_eq (e.project b x)
    (a.present i w)).symm.trans (e.atom x (a.present i w)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement
end
