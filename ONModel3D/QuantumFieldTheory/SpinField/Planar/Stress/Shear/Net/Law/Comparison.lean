module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Gain.Continuous
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Gain.Near

/-! One magnetic rescaling works for all fixed reporting distances,
all choices of the finite window, and every pair of adjacent cutoffs.
The visible lattice tensor is not needed in the comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior
open NonGaussian
open Critical.Interaction (Kernel)
open QFTInfra.WightmanAxiom (JointDistribution)
open Fixed StatisticalMechanics.PhaseDiagram

namespace Limit

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {N : MomentFamily 2}
    {J : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}
    {c : ℝ} {m : ℕ → ℕ} {k : ℕ} {d a D p : ℝ} {W : Grid.Window}

theorem Unit.uniformDecay (hc : Unit ν z Δ c m) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ N J K Δ)
    (hk : 1 ≤ (k:ℝ)) (hl : 4 ≤ (k:ℝ)) (ha : 0 < a) (hD : 1 ≤ D)
    (hsec : Root.Nets.SectorBound ν W k d a D p) :
    Gain.UniformDecay (window W c) (Grid.heights k d) k hk Δ μ :=
  (Gain.source_of_sector hν hl ha hD hsec).uniformDecay hν hS h hc hk hl

theorem exists_comparison (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ N J K Δ) :
    ∃ (c : ℝ) (m : ℕ → ℕ), Unit ν z Δ c m ∧ WeightedPairing ν z μ Δ c m ∧
      Pairing ν z μ Δ c m ∧ ∀ (W : Grid.Window) (k : ℕ) (hk : 1 ≤ (k:ℝ)),
      4 ≤ (k:ℝ) → ∀ {d a D p : ℝ}, 0 < a → 1 ≤ D →
      Root.Nets.SectorBound ν W k d a D p →
      Gain.UniformDecay (window W c) (Grid.heights k d) k hk Δ μ := by
  obtain ⟨c,m,hc,hw,hp⟩ := exists_pairing hν hS h
  exact ⟨c,m,hc,hw,hp,fun _ _ hk hl _ _ _ _ => hc.uniformDecay hν hS h hk hl⟩

end Limit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
