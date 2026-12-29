module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Angular

/-! A finite angular table representing a reflected word gives an exact
radial lift on every row. This also applies to a table chosen on a
common site set with another insertion. -/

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

open Expansion (Lift Admissible)
variable {hS : IsRawField S} {hu : ∀ i, 0 < u i}
    {B : ℕ → ℕ → Replica.Table} {q : Fin m → Bool} {hg : Valid g}

def Represents (ν : Thermal.Bond.State) (hS : IsRawField S) (f : RealTest)
    (Q : FieldLaw 2) (hu : ∀ i, 0 < u i) (q : Fin m → Bool) (hg : Valid g)
    (B : ℕ → ℕ → Replica.Table) : Prop :=
  ∀ j, ∀ᶠ i in atTop, ∀ σ,
    sample ν hS f Q (dimension f Q) (clock j) (hu i) (item q hg) σ =
      ∑ r, (B j i).weight r * Replica.cosine ((B j i).word r) σ

theorem Represents.lift (hB : Represents ν hS f Q hu q hg B) :
    Lift (vectorize Q (dimension f Q)) (form ν hS f Q hu)
      (fun j i => (B j i).read (level ν (u i))) (vectorize Q (dimension f Q) (item q hg)) := by
  intro j ε he
  refine ⟨item q hg,by simpa only [sub_self,norm_zero] using he,?_⟩
  filter_upwards [hB j] with i hi
  rw [form,← sample_measure,response_table ν _ _ _ hi,sub_self,abs_zero]
  exact he

theorem Represents.positive (hB : Represents ν hS f Q hu q hg B)
    (hν : IsFreeBoundaryState betaChi ν) (hb : Replica.Supported B) :
    Admissible (vectorize Q (dimension f Q)) (form ν hS f Q hu)
      (vectorize Q (dimension f Q) (item q hg)) :=
  (experiment hν u).read hb hB.lift

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
end
