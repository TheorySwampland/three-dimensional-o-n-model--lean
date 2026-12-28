module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Difference.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Difference.Single

/-!
# Independent point-splitting widths

A finite radial expansion is only used one coordinate at a time.
The spectral cutoff can exceed the cost of all remaining insertions
by the number of slots. No restriction on width ratios remains.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Difference

open Filter Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Insertion.Radial Fixed.Construction
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a r : ℝ}
    {ι X E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : ι → ℝ} {C : ℝ} {d : ℕ} {F : (ι → ℝ) → X → E}

/-- Simultaneous convergence on the positive orthant. Positions and
any other auxiliary data can be included in the uniform parameter. -/
theorem Rows.uniform [Fintype ι] [CompleteSpace E] (hr : Rows F K Δ a b C d)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist) :
    ∃ g : X → E, TendstoUniformly F g
      (𝓝[Set.pi Set.univ (fun _ : ι => Set.Ioi (0:ℝ))] 0) := by
  cases isEmpty_or_nonempty ι with
  | inl he =>
    refine ⟨F 0, fun v hv => Eventually.of_forall fun w x => ?_⟩
    rw [Subsingleton.elim w (0 : ι → ℝ)]
    exact refl_mem_uniformity hv
  | inr hn =>
    let L := ((↑(d + Fintype.card ι) : ℝ))
    have hL : 0 ≤ L := by unfold L; positivity
    have hh (i : ι) := controls hν hS h ht (b i) L (add_nonneg (hr.weights i) hL)
    choose s hs using hh
    have hf (i : ι) : FaceBound s (sampled F a) i := hr.face i (hs i)
    obtain ⟨H,hH⟩ := uniform_of_faces (fun i => (hs i).zero)
      (fun i => (hs i).nonneg) (hr.box hν hS h (Classical.choice hn)) hf
    exact Summation.uniform_of_single hr.positive hH (hr.single hν hS h ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Difference
end
