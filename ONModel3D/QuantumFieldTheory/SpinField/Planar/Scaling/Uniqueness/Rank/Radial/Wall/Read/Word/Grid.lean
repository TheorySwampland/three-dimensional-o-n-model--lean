module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Table

/-! Represent every leg of the charged word on a common finite set of
sites. Coefficients retain the lattice volume and the normalization of
the individual real magnetic component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word

open Critical Critical.Interaction MeasureTheory Filter
open NonGaussian (betaChi)
open QFTInfra.Foundation QFTInfra.CFT
open Thermal.Bond.Single
open Stress (magneticExtension)
open Stress.Multiple.Expansion.Window
open Stress.Shear.Net.Window (Atom radial radial_eq interior_of_valid)
open Equator.Rigid (normalizedKernel)
open Equator.Law (dimension)
open Thermal.Dose.Neutral.Fourier (Label cosine product leg)
open Thermal.Dose.Leg (Geometry)
open scoped Topology InnerProductSpace ComplexConjugate

variable {ν : Thermal.Bond.State} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ} {Δ : ℝ}
    {m k : ℕ} {g : Fin m → RealTest} {s : Spacing}

open Thermal.Infrared hiding sample
open Thermal.Bond (D D_pos)
open NonGaussian.Threshold (betaChi_pos)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram

variable {n : ℕ}

local notation "rad" => Thermal.Bond.width

def letter (q : Fin m → Bool) (Ω : Finset Site) (x : Fin m → Ω) : Replica.Word :=
  ∏ i, if q i then XY.evaluation (x i).val else (XY.evaluation (x i).val)⁻¹

def price (z : Spacing → Spacing) (a : Spacing) (g : Fin m → RealTest)
    (i : Fin m) (x : Site) :=
  a.val^3 * (z a).val * g i (OrderedPhase.samplePoint (inverseMesh a) x)

def grid (z : Spacing → Spacing) (a : Spacing) (q : Fin m → Bool)
    (g : Fin m → RealTest) (Ω : Finset Site) : Replica.Table :=
  Replica.toTable (letter q Ω) (fun x => ∏ i, price z a g i (x i).val)

def Covers (a : Spacing) (g : Fin m → RealTest) (Ω : Finset Site) : Prop :=
  ∀ i, ∀ x ∉ Ω, g i (OrderedPhase.samplePoint (inverseMesh a) x) = 0

variable {Ω : Finset Site}

theorem grid_positive (z : Spacing → Spacing) (a : Spacing) (q : Fin m → Bool)
    (hp : ∀ i x, 0 ≤ g i x) (Ω : Finset Site) : (grid z a q g Ω).Positive := by
  refine Replica.toTable_positive _ (fun x => Finset.prod_nonneg fun i _ => ?_)
  exact mul_nonneg (mul_nonneg (pow_nonneg a.property.le _) (z a).property.le) (hp _ _)

theorem grid_read (hS : IsRawField S) (z : Spacing → Spacing) (a : Spacing)
    (q : Fin m → Bool) (hΩ : Covers a g Ω) (σ : SpinConfiguration 2) :
    let B := grid z a q g Ω
    charge q g ((z a).val • S a σ) = ∑ r, B.weight r * Replica.cosine (B.word r) σ := by
  let c := fun x : Fin m → Ω => ∏ i, price z a g i (x i).val
  exact (on_window hS z a q g Ω hΩ σ).trans
    (Replica.toTable_read (letter q Ω) c (fun r => Replica.cosine r σ)).symm

def frame (ν : Thermal.Bond.State) (S : LatticeFamily) (f : RealTest)
    (Q : FieldLaw 2) (hh : 0 < gain Q) (hu : ∀ i, 0 < u i)
    (q : Fin m → Bool) (g : Fin m → RealTest) (W : ℕ → ℕ → Finset Site)
    (j i : ℕ) : Replica.Table :=
  grid (scale ν S f Q hh) (reciprocal (u i) (hu i)) q
    (image (dimension f Q) (clock j) g) (W j i)

theorem frame_represents (ν : Thermal.Bond.State) (hS : IsRawField S) (f : RealTest)
    (Q : FieldLaw 2) (hh : 0 < gain Q) (hu : ∀ i, 0 < u i)
    (q : Fin m → Bool) (hg : Valid g) {W : ℕ → ℕ → Finset Site}
    (hW : ∀ j, ∀ᶠ i in atTop, Covers (reciprocal (u i) (hu i))
      (image (dimension f Q) (clock j) g) (W j i)) :
    Represents ν hS f Q hu q hg (frame ν S f Q hh hu q g W) := by
  intro j
  filter_upwards [hW j] with i hi
  intro σ
  exact (scaled_sample ν hS f Q hh _ _ (hu i) q hg σ).trans
    (grid_read hS _ _ q hi σ)

theorem frame_positive (ν : Thermal.Bond.State) (S : LatticeFamily) (f : RealTest)
    (Q : FieldLaw 2) (hh : 0 < gain Q) (hu : ∀ i, 0 < u i) (q : Fin m → Bool)
    (hg : Valid g) (hp : ∀ i x, 0 ≤ g i x) (W : ℕ → ℕ → Finset Site) :
    Replica.Supported (frame ν S f Q hh hu q g W) := fun j => Eventually.of_forall fun _ =>
  grid_positive _ _ _ (fun i => (image_window (dimension f Q) (clock j) hg hp i).2) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
end
