module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Word.Part

/-! Decompose a complex reflected word into two real covariances and constant means. The means are fixed at all translated reflection levels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Word

open Filter MeasureTheory ProbabilityTheory Threshold Dipole
open StatisticalMechanics.PhaseDiagram
open XY (evaluation)
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 Normal shift)
open scoped ComplexConjugate Topology
variable {ι κ : Type} [Fintype ι] [Fintype κ] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {q : ι → Label} {s : κ → Label} {x : ι → Site} {y : κ → Site} {R v : ℕ}
    {n : Normal} {d : ℤ} {C t η : ℝ}

def score (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (q : ι → Label) (s : κ → Label) (x : ι → Site) (y : κ → Site) (b : Bool) :=
  ∫ σ, part ν R q x b σ * part ν R s y b σ ∂ν.toMeasure

theorem joined (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (q : ι → Label) (s : κ → Label) (x : ι → Site) (y : κ → Site) :
    kernel ν R (Sum.elim q (Label.flip ∘ s)) (Sum.elim x y) =
      score ν R q s x y true + score ν R q s x y false := by
  have hi (b : Bool) : Integrable (fun σ => part ν R q x b σ * part ν R s y b σ) ν.toMeasure :=
    ((part_cont ν R q x b).mul (part_cont ν R s y b)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [kernel_eq,score,score,← integral_add (hi true) (hi false)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
  simp [part,evalPart,read_sum,read_flip,Complex.mul_re]

theorem score_eq (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) (n : Normal)
    (d : ℤ) (j : ℕ) (q : ι → Label) (s : κ → Label) (x : ι → Site) (y : κ → Site) (b : Bool) :
    score ν R q s x (n.mirror (d-j) ∘ y) b =
      n.pair ν.toMeasure d (part ν R q x b) (part ν R s y b) j +
        (∫ σ, part ν R q x b σ ∂ν.toMeasure) * (∫ σ, part ν R s y b σ ∂ν.toMeasure) := by
  have hm := (reflected hν).1
  have hv := n.mirror_preserving hm (d-j)
  have he := integral_map hv.measurable.aemeasurable
    (f := part ν R s y b) (μ := ν.toMeasure) (by rw [hv.map_eq]; exact (part_cont ..).aestronglyMeasurable)
  rw [hv.map_eq] at he
  change _ = covariance (part ν R q x b) (n.reflect (d-j) (part ν R s y b)) ν.toMeasure + _
  rw [covariance_eq_sub (local_part ..).memLp (n.mem_reflect hm _ (local_part ..).memLp)]
  have hmean : (∫ σ, n.reflect (d-j) (part ν R s y b) σ ∂ν.toMeasure) =
      ∫ σ, part ν R s y b σ ∂ν.toMeasure := he.symm
  rw [hmean,sub_add_cancel]
  simp only [score,part_map]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Word
end
