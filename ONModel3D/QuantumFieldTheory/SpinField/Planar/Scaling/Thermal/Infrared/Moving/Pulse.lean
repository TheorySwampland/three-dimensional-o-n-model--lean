module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Image
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Board

/-! Finite real combinations of bounded exterior readings. The test
space is fixed and the lattice meshes change with the dyadic depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving

open Filter
open scoped Topology InnerProductSpace

open Critical Critical.Interaction MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Stress (ConformalLaw magneticExtension)
open Stress.Shear
open Stress.Shear.Net (localSpace)
open Stress.Shear.Net.Window (Atom Interior placed reflected radial)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Positive (Magnetic)
open Stress.Insertion.Radial (BoundedOrbit flow)
open Planar.Recovery.Layer.Match.Sphere (unit)
open Planar.Recovery.Layer.Match.Sphere renaming Row → Reading
open Uniqueness.Rank.Radial.Wall (RealizesRow)

variable {μ : FieldLaw 2} {K : Kernel 2} {Δ : ℝ} {X Y : Reading}

open StatisticalMechanics StatisticalMechanics.PhaseDiagram

abbrev Test := Cell outside →₀ ℝ

def Chart.image (h : Chart μ K Δ) : Test →ₗ[ℝ] Magnetic K Δ :=
  Finsupp.linearCombination ℝ h.outer

variable {S : LatticeFamily} (hS : IsRawField S)

def observe (a z : Spacing) : Test →ₗ[ℝ] Observable :=
  Finsupp.linearCombination ℝ (fun X : Cell outside => sample hS a z X.row)

def linearPair (π : ProbabilityMeasure (SpinConfiguration 2)) (X : Observable) : Observable →ₗ[ℝ] ℝ where
  toFun Y := Infrared.pairing π X Y
  map_add' Y Z := by
    simp only [Infrared.pairing,ContinuousMap.add_apply,mul_add]
    exact integral_add (integrable_mul π X Y) (integrable_mul π X Z)
  map_smul' c Y := by
    simp only [Infrared.pairing,ContinuousMap.smul_apply,smul_eq_mul,
      RingHom.id_apply,mul_left_comm (X _) c,integral_const_mul]

def pulse (Δ : ℝ) (a z : ℕ → Spacing) (j i : ℕ) :=
  observe hS (scaledMesh (beat j) (a i)) (scaledUnit Δ (beat j) (z i))

def form (Δ : ℝ) (a z : ℕ → Spacing) (L : ℕ → Infrared.Row) (G : ℝ → ℝ) (H : Dipole)
    (r w : ℕ → ℝ) (j i : ℕ) : Test →ₗ[ℝ] ℝ :=
  (linearPair (L i).state (source L G H r w i)).comp (pulse hS Δ a z j i)

theorem observe_atom (a z : Spacing) (X : Cell outside) (c : ℝ) :
    observe hS a z (Finsupp.single X c) = c • sample hS a z X.row :=
  Finsupp.linearCombination_single ..

theorem Chart.image_atom (h : Chart μ K Δ) (X : Cell outside) (c : ℝ) :
    h.image (Finsupp.single X c) = c • h.outer X :=
  Finsupp.linearCombination_single ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving
end
