module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Multiply.Strong
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Forward

/-! Pullback of multiplication on a common probability space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet

open Critical Scaling Strong Filter MeasureTheory
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open scoped Topology ComplexInnerProductSpace

theorem pull_mul {Ξ Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω]
    {ρ : Measure Ξ} {τ : Measure Ω} {f : Ξ → Ω} (hf : MeasurePreserving f ρ τ)
    (F : Ω → ℝ) (hF : Measurable F) (hb : ∀ ω, |F ω| ≤ 1) (x : Lp ℂ 2 τ) :
    Embedding.pull hf (mul τ F hF hb x) =
      mul ρ (F ∘ f) (hF.comp hf.measurable) (fun ξ => hb (f ξ)) (Embedding.pull hf x) := by
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving _ hf).trans ?_
  refine (hf.quasiMeasurePreserving.ae_eq_comp (mul_ae τ F hF hb x)).trans ?_
  refine EventuallyEq.trans ?_ (mul_ae _ _ _ _ _).symm
  filter_upwards [Lp.coeFn_compMeasurePreserving x hf] with ξ hξ
  exact congrArg (fun z : ℂ => (F (f ξ) : ℂ) * z) hξ.symm

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {F : ℕ → SpinConfiguration 2 → ℝ} {H : Field 2 → ℝ}
    (hF : ∀ n, Measurable (F n)) (hf : ∀ n σ, |F n σ| ≤ 1)
    (hH : Measurable H) (hb : ∀ φ, |H φ| ≤ 1)
    (hs : Tendsto (fun n => ∫ ξ, (F n (π n ξ) - H (G ξ))^2 ∂ρ) atTop (𝓝 0))

include hs in
theorem multiply_limit {u : ℕ → Lp ℂ 2 ν.toMeasure} {x : Lp ℂ 2 μ.toMeasure}
    (hu : Tendsto (fun n => Embedding.pull (r.mesh n) (u n)) atTop (𝓝 (Embedding.pull r.field x))) :
    Tendsto (fun n => Embedding.pull (r.mesh n) (mul ν.toMeasure (F n) (hF n) (hf n) (u n))) atTop
      (𝓝 (Embedding.pull r.field (mul μ.toMeasure H hH hb x))) := by
  simp only [pull_mul]
  apply tendsto_of_tendsto_of_dist (mul_strong ρ (fun n => F n ∘ π n) (H ∘ G)
    (fun n => (hF n).comp (r.mesh n).measurable) (hH.comp r.field.measurable)
    (fun n ξ => hf n (π n ξ)) (fun ξ => hb (G ξ)) hs (Embedding.pull r.field x))
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (tendsto_iff_dist_tendsto_zero.mp hu)
  rw [dist_comm,dist_eq_norm,dist_eq_norm,← map_sub]
  exact ((mul _ _ _ _).le_of_opNorm_le (mul_norm _ _ _ _) _).trans_eq (one_mul _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet
end
