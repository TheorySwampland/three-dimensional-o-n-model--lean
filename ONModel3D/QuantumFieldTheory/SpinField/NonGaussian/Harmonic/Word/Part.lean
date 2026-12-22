module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Word.Value

/-! Separate real and imaginary parts on the actual range of the word. Site maps transport all factors at once. -/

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

def evalPart (b : Bool) (a : ℂ) : ℝ := if b then a.re else a.im

def part (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (q : ι → Label) (x : ι → Site) (b : Bool) (σ : SpinConfiguration 2) :=
  evalPart b (read ν R q x σ)

theorem part_cont (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (q : ι → Label) (x : ι → Site) (b : Bool) : Continuous (part ν R q x b) := by
  cases b
  · exact Complex.continuous_im.comp (continuous_read ..)
  exact Complex.continuous_re.comp (continuous_read ..)

theorem local_part (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (q : ι → Label) (x : ι → Site) (b : Bool) :
    IsLocalL2 ν.toMeasure (Set.range x) (part ν R q x b) := by
  have he := part_cont ν R q x b
  refine ⟨he.measurable,he.memLp_of_hasCompactSupport (.of_compactSpace _),fun σ τ he => ?_⟩
  have hh : circle q x σ = circle q x τ := by
    let ev (z : Site → Circle) : XY.Charge Site →* Circle := ⟨⟨fun p => p z,rfl⟩,fun _ _ => rfl⟩
    change ev (fun w => XY.point (σ w)) (∏ i, Label.atom (x i) (q i)) =
      ev (fun w => XY.point (τ w)) (∏ i, Label.atom (x i) (q i))
    rw [map_prod,map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hx : σ (x i) = τ (x i) := he _ ⟨i,rfl⟩
    have hv : ev (fun w => XY.point (σ w)) (evaluation (x i)) =
        ev (fun w => XY.point (τ w)) (evaluation (x i)) := congrArg XY.point hx
    cases q i <;> simp only [Label.atom,map_inv,map_pow,hv]
  simp only [part,read,hh]

theorem part_map (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (q : ι → Label) (x : ι → Site) (T : Site → Site) (b : Bool) (σ : SpinConfiguration 2) :
    part ν R q (T ∘ x) b σ = part ν R q x b (σ ∘ T) := by
  unfold part
  rw [read_map ν R q x (T ∘ x) T σ (fun _ => rfl)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Word
end
