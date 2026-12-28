module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Control

/-! # Combining local observables at a common radius -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

variable {ν : Law} {r : ℕ} {B C : ℝ} {X Y : Observable}

namespace Controlled

theorem mono (h : Controlled ν r B X) (hBC : B ≤ C) : Controlled ν r C X where
  nonneg := h.nonneg.trans hBC
  bounded := h.bounded
  support := h.support
  moment μ hμ := (h.moment μ hμ).trans (pow_le_pow_left₀ h.nonneg hBC 2)

theorem comp (h : Controlled ν r B X) (hν : IsFreeBoundaryState betaChi ν)
    (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    Controlled ν r B (fun σ => X (σ ∘ signedPermutation π (direction ∘ s))) where
  nonneg := h.nonneg
  bounded := h.bounded.reindex _
  support _ _ hh := h.support (fun _ hx => hh _ (signedPermutation_mem_box π s hx))
  moment μ hμ := (integral_signedPermutation (hμ.cubic hν) π s
    (bounded_sq h.bounded).1).le.trans (h.moment μ hμ)

theorem internal (h : Controlled ν r B X) (hν : IsFreeBoundaryState betaChi ν) :
    Controlled ν r B (internalAverage X) where
  nonneg := h.nonneg
  bounded := h.bounded.internalAverage
  support := internalAverage_dependsOn h.support
  moment μ hμ := by
    have hd : DependsOn (fun σ => (X σ) ^ 2) (box r : Set Site) :=
      fun _ _ e => congrArg (· ^ 2) (h.support e)
    have hm := h.moment μ hμ
    rw [← hμ.average hν (bounded_sq h.bounded) hd] at hm
    refine (integral_mono ((bounded_sq h.bounded.internalAverage).integrable μ)
      ((bounded_sq h.bounded).internalAverage.integrable μ) ?_).trans hm
    intro σ
    have hi {Y : Observable} (hY : IsBoundedObservable Y) :
        Integrable (fun g => Y (rotateConfig (spinAction g) σ)) (uniformGroup 2).toMeasure := by
      obtain ⟨C, hC⟩ := hY.2
      have hg := hY.1.comp ((continuous_group_config 2).comp
        (continuous_id.prodMk (continuous_const (y := σ)))).measurable
      exact Integrable.of_bound hg.aestronglyMeasurable C
        (.of_forall fun _ => (Real.norm_eq_abs _).le.trans (hC _))
    exact sq_average_le (hi h.bounded) (hi (bounded_sq h.bounded))

theorem mul (h : Controlled ν r B X) (a : ℝ) :
    Controlled ν r (|a| * B) (fun σ => a * X σ) where
  nonneg := mul_nonneg (abs_nonneg _) h.nonneg
  bounded := h.bounded.smul a
  support _ _ e := congrArg (a * ·) (h.support e)
  moment μ hμ := by
    simp only [mul_pow, integral_const_mul, sq_abs]
    exact mul_le_mul_of_nonneg_left (h.moment μ hμ) (sq_nonneg _)

theorem mul_le (h : Controlled ν r B X) {a : ℝ} (ha : |a| ≤ C) :
    Controlled ν r (C * B) (fun σ => a * X σ) :=
  (h.mul a).mono (mul_le_mul_of_nonneg_right ha h.nonneg)

theorem sum {ι : Type} [Fintype ι] (F : ι → Observable)
    (hB : 0 ≤ B) (h : ∀ i, Controlled ν r B (F i)) :
    Controlled ν r ((Fintype.card ι : ℝ) * B) (fun σ => ∑ i, F i σ) := by
  have hb := IsBoundedObservable.sum F (fun i => (h i).bounded)
  refine ⟨by positivity, hb, fun _ _ hh => Finset.sum_congr rfl
    (fun i _ => (h i).support hh), fun μ hμ => ?_⟩
  have hi (i : ι) := (bounded_sq (h i).bounded).integrable μ
  have hs (σ : SpinConfiguration 2) : (∑ i, F i σ) ^ 2 ≤
      (Fintype.card ι : ℝ) * ∑ i, (F i σ) ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : ι => (1 : ℝ)) (fun i => F i σ)
  refine (integral_mono ((bounded_sq hb).integrable μ)
    ((integrable_finsetSum _ (fun i _ => hi i)).const_mul _) hs).trans ?_
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]
  calc
    _ ≤ (Fintype.card ι : ℝ) * ∑ _i : ι, B ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
        (h i).moment μ hμ) (Nat.cast_nonneg _)
    _ = _ := by simp [sq, mul_assoc, mul_left_comm, mul_comm]

end Controlled

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid
end
