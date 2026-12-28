module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Weighted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Plan

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Definition

/-! # Moment bounds averaged over the public plan -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

open Mesh.Grid
open scoped ENNReal

variable {I : Type} [Fintype I] {T : Table I} {ν μ : Law} {r p : ℕ}
    {M a B L : ℝ} {w : Weight I}

variable {Ω : Type} [MeasurableSpace Ω] {D : Ω → Table I} {V : Ω → Weight I}

theorem centered_bound_of_signal (hT : Regular ν r a B T) {C : ℝ}
    (hs : ∀ u σ, |T.signal u σ| ≤ C)
    (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M) (hL : 0 ≤ L) (hw : Bounded T M L w)
    (σ : SpinConfiguration 2) :
    ‖centered ν (root ν M w T) σ‖ ≤
      2 * (L / 4096 * factor a B M I *
        (1 + Fintype.card (I × Fin 2) * noiseMoment + Fintype.card (I × Fin 2) * C ^ 12)) := by
  let A := L / 4096 * factor a B M I *
    (1 + Fintype.card (I × Fin 2) * noiseMoment + Fintype.card (I × Fin 2) * C ^ 12)
  have hf := factor_nonneg ha hB hM I
  have he (τ) : ‖root ν M w T τ‖ ≤ A :=
    (root_majorant hT ha hB hM hL hw τ).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (twelfth_le fun u => hs u τ)) (by positivity))
  have hi := norm_integral_le_of_norm_le_const (μ := ν.toMeasure)
    (f := root ν M w T) (C := A) (.of_forall he)
  rw [probReal_univ, mul_one] at hi
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (he σ) hi)

theorem integrable_centered_plan (π : ProbabilityMeasure Ω) (hP : MeasurablePlan M D)
    (hT : ∀ ω, Regular ν r a B (D ω))
    (hs : ∃ C : ℝ, ∀ ω u σ, |(D ω).signal u σ| ≤ C)
    (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M) (hL : 0 ≤ L)
    (hw : ∀ ω, Bounded (D ω) M L (V ω)) (hm : ∀ n i b, Measurable fun ω => V ω n i b)
    (σ : SpinConfiguration 2) :
    Integrable (fun ω => centered ν (root ν M (V ω) (D ω)) σ) π.toMeasure := by
  obtain ⟨C, hC⟩ := hs
  have he := (measurable_centered_with ν hP hm).comp
    (measurable_id.prodMk (measurable_const (a := σ)))
  exact Integrable.of_bound he.aestronglyMeasurable _ (.of_forall fun ω =>
    centered_bound_of_signal (hT ω) (hC ω) ha hB hM hL (hw ω) σ)

theorem centered_joint (π : ProbabilityMeasure Ω) (hP : MeasurablePlan M D)
    (hT : ∀ ω, Regular ν r a B (D ω))
    (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M) (hL : 0 ≤ L)
    (hw : ∀ ω, Bounded (D ω) M L (V ω)) (hm : ∀ n i b, Measurable fun ω => V ω n i b)
    (hp : 1 ≤ p) (hμ : Input ν r μ) :
    let f := fun x : Ω × SpinConfiguration 2 => centered ν (root ν M (V x.1) (D x.1)) x.2
    MemLp f p (π.toMeasure.prod μ.toMeasure) ∧
      lpNorm f p (π.toMeasure.prod μ.toMeasure) ≤
        2 * (L / 4096 * cost a B M I (powerPrice a B p)) := by
  have hq := cost_nonneg ha hB hM I (powerPrice_nonneg ha hB p)
  exact joint_moment (F := fun ω => centered ν (root ν M (V ω) (D ω))) hp (by positivity)
    (measurable_centered_with ν hP hm) (fun ω => centered_lp (hT ω) ha hB hM hL (hw ω) hp hμ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
