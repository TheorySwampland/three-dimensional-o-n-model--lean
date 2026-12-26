module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed.Slab

/-! An ordinary test in a null direction. The response against a word is a linear
functional of the finitely supported lattice window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Selector
open Selector.Circle (skew skew_bounds look)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R n : ℕ} {κ L C : ℝ} {f : Fin N → ℝ} {w : Site →₀ ℝ} {W : List (Label N)}

/-- Ordinary labels using the real-axis normalization. -/
def leg (f : Fin N → ℝ) (x : Site) : Label N := ⟨false,f,x⟩

def pole (f : Fin N → ℝ) (x : Site) : Label N := ⟨true,f,x⟩

/-- The random variable obtained by testing a magnetic leg. -/
def wave (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (f : Fin N → ℝ) (w : Site →₀ ℝ) (σ : SpinConfiguration N) :=
  ∑ x ∈ w.support, (w x : ℂ) * (leg f x).value i j ν R σ

/-- The response to the magnetic test. -/
def probe (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (f : Fin N → ℝ) (W : List (Label N)) : (Site →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun x => mean i j ν R (leg f x :: W)

theorem probe_sum (w : Site →₀ ℝ) :
    probe i j ν R f W w = ∑ x ∈ w.support, w x * mean i j ν R (leg f x :: W) := by
  simp only [probe,Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul]

theorem probe_site (x : Site) :
    probe i j ν R f W (Finsupp.single x 1) = mean i j ν R (leg f x :: W) := by
  rw [probe,Finsupp.linearCombination_single,one_smul]

theorem probe_integral (w : Site →₀ ℝ) :
    probe i j ν R f W w =
      (∫ σ, wave i j ν R f w σ * value i j ν R W σ ∂ν.toMeasure).re := by
  have hi (x : Site) : Integrable
      (fun σ => (w x : ℂ) * value i j ν R (leg f x :: W) σ) ν.toMeasure :=
    (continuous_const.mul (continuous_value _)).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [probe_sum]
  simp only [wave,Finset.sum_mul,mul_assoc,← value_cons]
  rw [integral_finsetSum _ fun k _ => hi k,Complex.re_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [integral_const_mul,Complex.re_ofReal_mul,mean]

/-- The response to a sampled continuum window. -/
def test (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (f : Fin N → ℝ)
    (W : ℕ → List (Label N)) (L R : ℕ) : (Space → ℝ) →ₗ[ℝ] ℝ where
  toFun φ := probe i j ν R f (W R) (sample R L φ)
  map_add' φ ψ := by
    have he : sample R L (φ + ψ) = sample R L φ + sample R L ψ := by
      ext
      simp only [sample_apply,Pi.add_apply,Finsupp.add_apply]
      split_ifs <;> simp [add_div]
    rw [he,map_add]
  map_smul' t φ := by
    have he : sample R L (t • φ) = t • sample R L φ := by
      ext
      simp [sample_apply,mul_div_assoc,mul_ite]
    rw [he,map_smul]
    rfl

theorem test_eq {W : ℕ → List (Label N)} {L : ℕ} {φ : Space → ℝ} :
    test i j ν f W L R φ = probe i j ν R f (W R) (sample R L φ) := rfl

theorem wave_expression (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (hf : ∑ a ∈ Finset.univ.erase i, f a ^ 2 ≤ 1) (hw : (w.sum fun _ r => |r|) ≤ C)
    (hs : ∀ x ∈ w.support, ‖x‖ ≤ L * R) (hn : 1 ≤ n) (κ : ℝ) :
    Expression i j ν R (Fits i κ L R n w.support) C (wave i j ν R f w) := by
  refine ⟨Site,w.support,w,fun x => [leg f x],hw,fun x hx => ?_,fun _ => by simp [value,wave]⟩
  refine ⟨hn,⟨?_,?_,by simp⟩,?_⟩
  · intro d hd
    rw [List.mem_singleton.mp hd]
    exact ⟨hf,by simp [leg]⟩
  · intro d hd
    rw [List.mem_singleton.mp hd]
    exact hs _ hx
  · intro d hd
    rw [List.mem_singleton.mp hd]
    exact hx

theorem continuous_wave (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (f : Fin N → ℝ) (w : Site →₀ ℝ) : Continuous (wave i j ν R f w) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (Label.continuous _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
