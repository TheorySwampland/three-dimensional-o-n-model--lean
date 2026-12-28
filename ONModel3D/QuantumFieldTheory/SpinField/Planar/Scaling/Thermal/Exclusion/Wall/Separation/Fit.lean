module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Replica
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Finite

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Finite

/-! Lift the quadratic objective of a finite-valued predictor from
the field record to the original angular representatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι Γ I : Type*} [Fintype Γ] [MeasurableSpace Γ]
  [MeasurableSingletonClass Γ] {l : Filter ι} {j : ι → ℕ} {t : ℝ} {B D : ι → Set Site}
  {h : Realizes ν S p u Q} {g : I → Annulus t} {b : (I → ℝ) → Γ} {L : ι → Spin → Γ}

theorem Table.weighted (ha : Table h l j g L b) (hS : IsRawField S)
    (f : Γ → ℝ) (G : Decision I) :
    Tendsto (fun i => ∫ σ, (G.pull g).lattice h (j i) σ * f (L i σ) ∂vacuum) l
      (𝓝 (∫ x, G.read x * f (b x) ∂record g Q)) := by
  have ht := tendsto_finsetSum Finset.univ (fun k _ => (ha.mixed k G).mul_const (f k))
  simp_rw [← integral_mul_const] at ht
  rw [by_level ha.measurable (fun k => (G.first (record g Q)).mul_const (f k))] at ht
  exact ht.congr fun i => by_level (ha.observed i)
    (fun k => ((lattice_valid h hS (G.pull g) (j i)).int vacuum).mul_const (f k))

def fit (μ : Measure (I → ℝ)) (F : Decision I) (Y : (I → ℝ) → ℝ) :=
  2 * (∫ x, F.read x * Y x ∂μ) - (∫ x, Y x * Y x ∂μ)

theorem Table.fit (ha : Table h l j g L b) (hS : IsRawField S)
    (f : Γ → ℝ) (G : Decision I) :
    Tendsto (fun i => objective ((G.pull g).lattice h (j i)) (f ∘ L i)) l
      (𝓝 (Patch.fit (record g Q) G (f ∘ b))) := by
  have ht := ha.weighted hS (fun k => f k * f k) (Decision.one I)
  have he (n : ℕ) (σ : Spin) : ((Decision.one I).pull g).lattice h n σ = 1 := rfl
  simp only [he,Decision.read_one,one_mul] at ht
  exact ((ha.weighted hS f G).const_mul 2).sub ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
end
