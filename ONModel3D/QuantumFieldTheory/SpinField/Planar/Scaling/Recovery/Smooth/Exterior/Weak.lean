module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Mesh

/-!
# Exterior estimates on a weak limit

The pair of bounds is closed under weak convergence for bounded
continuous readings. The same coefficient works for all subsequences,
including those with different magnetic units.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior

open Critical NonGaussian Scaling MeasureTheory ProbabilityTheory Filter
open scoped Topology BoundedContinuousFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {μ : FieldLaw 2} {z : Spacing → Spacing} {C M N : ℝ}

def ContinuousBound (μ : FieldLaw 2) (C : ℝ) : Prop :=
  ∀ r s : ℝ, 0 < r → 2*r ≤ s → ∀ (X Y : Field 2 →ᵇ ℝ) (M N : ℝ),
    Measurable[information (core r)] X → Measurable[information (outside s)] Y →
    (∀ ω, |X ω| ≤ M) → (∀ ω, |Y ω| ≤ N) →
      Pair μ.toMeasure X Y M N (C * Real.sqrt (r / s))

variable {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → FieldLaw 2}

theorem Pair.limit {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {ρ' : ι → Measure Ω} {X Y : Ω → ℝ} {X' Y' : ι → Ω → ℝ}
    (h : ∀ᶠ i in l, Pair (ρ' i) (X' i) (Y' i) M N C)
    (hc : Tendsto (fun i => covariance (X' i) (Y' i) (ρ' i)) l (𝓝 (covariance X Y ρ)))
    (hv : Tendsto (fun i => ∫ ω, Y' i ω ^ 2 ∂ρ' i) l (𝓝 (∫ ω, Y ω ^ 2 ∂ρ))) :
    Pair ρ X Y M N C :=
  ⟨le_of_tendsto hc.abs (h.mono fun _ hi => hi.1),
    le_of_tendsto_of_tendsto (hc.pow 2) (hv.const_mul _) (h.mono fun _ hi => hi.2)⟩

theorem weak_pair (h : Tendsto u l (𝓝 μ)) (X Y : Field 2 →ᵇ ℝ)
    (hb : ∀ᶠ i in l, Pair (u i).toMeasure X Y M N C) :
    Pair μ.toMeasure X Y M N C := by
  have hu := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h
  have hi (F : Field 2 →ᵇ ℝ) (v : FieldLaw 2) : MemLp F 2 v.toMeasure :=
    MemLp.of_bound F.continuous.measurable.aestronglyMeasurable ‖F‖
      (.of_forall F.norm_coe_le_norm)
  apply Pair.limit hb
  · simp only [covariance_eq_sub (hi X _) (hi Y _)]
    exact (hu (X * Y)).sub ((hu X).mul (hu Y))
  simp only [sq]
  exact hu (Y * Y)

theorem weak (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (l : Filter ι) [l.NeBot] :
    ∃ C : ℝ, 0 < C ∧ ∀ S : LatticeFamily, IsRawField S →
      ∀ (z : Spacing → Spacing) (a : ι → Spacing), Tendsto a l atBot →
      ∀ μ : FieldLaw 2, Tendsto (fun i => law ν S z (a i)) l (𝓝 μ) →
        ContinuousBound μ C := by
  obtain ⟨C,hC,hc⟩ := mesh hν ht
  refine ⟨C,hC,?_⟩
  intro S hS z a ha μ h r s hr hs X Y M N hX hY hM hN
  exact weak_pair h X Y ((ha.eventually (hc r s hr hs)).mono fun _ hi =>
    hi S hS z X Y M N hX hY hM hN)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior
end
