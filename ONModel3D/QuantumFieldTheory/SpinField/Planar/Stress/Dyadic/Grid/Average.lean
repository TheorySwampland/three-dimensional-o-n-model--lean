module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Action

/-! # Public randomization and centering on the original lattice -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

variable {ν μ : Law} {r : ℕ} {X : Observable} {B : ℝ}

namespace Controlled

theorem abs_mean (h : Controlled ν r B X) :
    |∫ σ, X σ ∂ν.toMeasure| ≤ B := by
  refine (sq_le_sq₀ (abs_nonneg _) h.nonneg).mp ?_
  rw [sq_abs]
  exact (sq_average_le (h.bounded.integrable ν) ((bounded_sq h.bounded).integrable ν)).trans
    (h.moment ν (Or.inl rfl))

theorem center (h : Controlled ν r B X) : Controlled ν r (2 * B) (centered ν X) := by
  let u := ∫ σ, X σ ∂ν.toMeasure
  have hc : IsBoundedObservable (centered ν X) :=
    h.bounded.sub ⟨measurable_const, |u|, fun _ => le_rfl⟩
  have hB := h.nonneg
  refine ⟨by positivity, hc, fun _ _ he => congrArg (· - u) (h.support he), ?_⟩
  intro μ hμ
  have he (σ) : (centered ν X σ) ^ 2 ≤ 2 * (X σ ^ 2 + u ^ 2) := by
    change (X σ - u) ^ 2 ≤ _
    nlinarith [sq_nonneg (X σ + u)]
  have hi := (bounded_sq h.bounded).integrable μ
  refine (integral_mono ((bounded_sq hc).integrable μ)
    ((hi.add (integrable_const _)).const_mul _) he).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add hi (integrable_const _), integral_const,
    probReal_univ, one_smul]
  have hu : u ^ 2 ≤ B ^ 2 := sq_le_sq.mpr (h.abs_mean.trans (le_abs_self B))
  linarith [h.moment μ hμ]

theorem average {Ω : Type} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω) {F : Ω → Observable}
    (hB : 0 ≤ B) (h : ∀ ω, Controlled ν r B (F ω))
    (hm : Measurable fun p : Ω × SpinConfiguration 2 => F p.1 p.2)
    {L : ℝ} (hb : ∀ ω σ, |F ω σ| ≤ L) :
    Controlled ν r B (fun σ => ∫ ω, F ω σ ∂P.toMeasure) := by
  have hv (ω σ) : ‖F ω σ‖ ≤ L := (Real.norm_eq_abs _).le.trans (hb _ _)
  have hw (ω σ) : ‖(F ω σ) ^ 2‖ ≤ L ^ 2 := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hv ω σ) 2
  have hc : IsBoundedObservable (fun σ => ∫ ω, F ω σ ∂P.toMeasure) := by
    refine ⟨(hm.stronglyMeasurable.integral_prod_left' (μ := P.toMeasure)).measurable,
      L, fun σ => ?_⟩
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := P.toMeasure) (f := fun ω => F ω σ)
        (C := L) (.of_forall fun ω => hv ω σ)
  refine ⟨hB, hc, fun _ _ he =>
    integral_congr_ae (.of_forall fun ω => (h ω).support he), fun μ hμ => ?_⟩
  have hi : Integrable (fun p : Ω × SpinConfiguration 2 => (F p.1 p.2) ^ 2)
      (P.toMeasure.prod μ.toMeasure) :=
    Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable (L ^ 2)
      (.of_forall fun p => hw p.1 p.2)
  have hs (σ) : (∫ ω, F ω σ ∂P.toMeasure) ^ 2 ≤ ∫ ω, (F ω σ) ^ 2 ∂P.toMeasure := by
    have he : Measurable (fun ω => F ω σ) :=
      hm.comp (measurable_id.prodMk measurable_const)
    exact sq_average_le (Integrable.of_bound he.aestronglyMeasurable L
      (.of_forall fun ω => hv ω σ))
      (Integrable.of_bound (he.pow_const 2).aestronglyMeasurable (L ^ 2)
        (.of_forall fun ω => hw ω σ))
  refine (integral_mono ((bounded_sq hc).integrable μ) hi.integral_prod_right hs).trans ?_
  refine (integral_integral_swap (f := fun ω σ => (F ω σ) ^ 2) hi).symm.le.trans ?_
  refine (integral_mono hi.integral_prod_left (integrable_const (B ^ 2))
    (fun ω => (h ω).moment μ hμ)).trans_eq ?_
  rw [integral_const, probReal_univ, one_smul]

end Controlled

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid
end
