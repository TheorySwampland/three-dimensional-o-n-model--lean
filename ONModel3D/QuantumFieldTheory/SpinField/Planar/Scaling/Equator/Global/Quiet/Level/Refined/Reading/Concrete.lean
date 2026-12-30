module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Reading.Source
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Cut.Atomic

/-! Every sufficiently fine common chart yields a finite expansion
of the physical latitude table. This statement includes the
finiteness of all the required two-atom measurements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Reading

open Set Metric Real
open Physical (arc core hull north south first last)
open UniqueCFT.Geometry (angleWidth angleWidth_pos)

variable {n k l : ℕ} {s t a b κ : ℝ} {E F : Set ℂ} {f : Set ℂ → ℝ}

open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Modular.Inclusion (Ground)
open Corner (Rotations rotateSphere)
open Corner.Shape (reading_fixed)
open scoped Pointwise

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {ξ : ℝ → H} {x Ω : H}
    {z : ℝ × ℝ} {T : ℝ}

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Loop.Ratio (radius)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {P : FieldLaw 2}

theorem physical (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    OnSource hν hS hp P (fun G ξ _ _ => Expanded G ξ) :=
  actual hν hS hp (Read.Cut.atomic hν hS hp)

theorem finite_table (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    OnSource hν hS hp P (fun G ξ _ _ => ∀ᶠ T in atTop, ∀ θ : ℝ, ∀ᵐ r : ℝ,
      (θ,r) ∈ Loop.patch → ∀ n : ℕ, 0 < n → ∀ᶠ a in 𝓝[>] (0:ℝ),
        let z := (θ,r)
        let κ := radius z
        ∃ K : Finset ℂ, Covers κ a K ∧ ∃ g : Finset (Finset (Labels n a K)) → ℝ,
          Mesh (Table.net G z) (ξ T) G.vacuum κ a (overlay n κ a K) g ∧
          let u := value (Table.net G z) (ξ T) G.vacuum κ a (overlay n κ a K) g
          Table.table G (ξ T) z n =
            Table.ends (u (core κ)) (u (hull κ)) (arcMean n u κ) (Loop.arc n)) :=
  physical hν hS hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Reading
