module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Sensor

/-! Each positive letter probability p is the likelihood at zero
of two real coordinates, each equal to the square root of −log p.
This equality is pointwise, including after fixing arbitrary spins.
It permits the same finite-volume Gibbs updates as the noisy panels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Sensor

open MeasureTheory ProbabilityTheory StatisticalMechanics
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Block (tile)
open StatisticalMechanics.FixedCenter.Five
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] {c : Site} {L n : ℕ} (P : Sensor A c L)

def code (y : Word A n) (i : ↥(box n) × Fin 2) (σ : Ω) : ℝ :=
  Real.sqrt (-Real.log ((P.read σ i.1.val).mass (y i.1)))

theorem measurable_code (y : Word A n) (i : ↥(box n) × Fin 2) :
    Measurable (P.code y i) :=
  ((P.measurable _ _).log.neg).sqrt

theorem code_depends (y : Word A n) (i : ↥(box n) × Fin 2) :
    DependsOn (P.code y i) (tile c L i.1.val : Set Site) := by
  intro σ τ h
  exact congrArg (fun x => Real.sqrt (-Real.log x)) (P.support i.1.val (y i.1) h)

theorem local_code (y : Word A n) (i : ↥(box n) × Fin 2) :
    Block.Local L (P.code y i) := by
  refine ⟨_,P.code_depends y i,fun x hx z hz => ?_⟩
  change x ∈ tile c L i.1.val at hx
  change z ∈ tile c L i.1.val at hz
  rw [← dist_eq_norm,Block.width]
  push_cast
  exact (dist_triangle_right _ _ _).trans
    ((add_le_add (Block.tile_dist hx) (Block.tile_dist hz)).trans (by linarith))

theorem likelihood (y : Word A n) (σ : Ω) :
    Posterior.likelihood (P.code y) 0 σ = P.weight y σ := by
  rw [Posterior.likelihood,Fintype.sum_prod_type,← Finset.sum_neg_distrib,
    Finset.sum_div,Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hp := (P.read σ i.val).positive (y i)
  have h := Real.log_nonpos hp.le ((P.read σ i.val).le_one (y i))
  simp only [Pi.zero_apply,zero_sub,neg_sq,code,Real.sq_sqrt (neg_nonneg.mpr h),
    Fin.sum_univ_two]
  exact Eq.trans (congrArg Real.exp (by ring)) (Real.exp_log hp)

def mass (ν : ProbabilityMeasure Ω) (y : Word A n) :=
  ∫ σ, P.weight y σ ∂ν.toMeasure

theorem mass_pos (ν : ProbabilityMeasure Ω) (y : Word A n) : 0 < P.mass ν y := by
  simpa only [mass,P.likelihood] using Posterior.evidence_pos ν (P.measurable_code y) 0

variable [MeasurableSpace A] [MeasurableSingletonClass A]

def posterior (ν : ProbabilityMeasure Ω) (n : ℕ) : Kernel (Word A n) Ω :=
  ⟨fun y => Heat.post ν.toMeasure (Posterior.table (P.code y)) 1 0,measurable_of_finite _⟩

instance posterior_markov (ν : ProbabilityMeasure Ω) (n : ℕ) :
    IsMarkovKernel (P.posterior ν n) :=
  ⟨fun y => Heat.probability_post ν.toMeasure
    (Posterior.measurable_table (P.measurable_code y)) one_pos _⟩

theorem posterior_mean (ν : ProbabilityMeasure Ω) (y : Word A n) (F : Ω → ℝ) :
    P.mass ν y * (∫ σ, F σ ∂P.posterior ν n y) =
      ∫ σ, P.weight y σ * F σ ∂ν.toMeasure := by
  have he := Posterior.posterior_eq_integral ν (P.measurable_code y) 0 F
  unfold Posterior.posterior at he
  simp_rw [P.likelihood,mul_comm (F _)] at he
  exact (congrArg (P.mass ν y * ·) he.symm).trans
    (mul_div_cancel₀ _ (P.mass_pos ν y).ne')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Sensor
end
