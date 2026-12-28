module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Cutoff
import Mathlib.MeasureTheory.Constructions.Pi

/-! A product of finitely many excised tests converges against its
compact moment kernel, including intersecting supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open MeasureTheory Filter
open scoped Topology InnerProductSpace
open Critical QFTInfra.Foundation
open Critical.Interaction (Kernel)

variable {μ : FieldLaw 2} {K : Kernel 2} {n : ℕ} {x : Point 2}

structure Approximates (x : Point 2) (g : ℕ → RealTest) (f : RealTest) : Prop where
  compact : HasCompactSupport ⇑f
  support : ∀ j, HasCompactSupport ⇑(g j)
  bound : ∀ j y, |g j y| ≤ |f y|
  eventually : ∀ y, y ≠ x → ∀ᶠ j in atTop, g j y = f y

theorem Approximates.constant {f : RealTest} (hf : HasCompactSupport ⇑f) :
    Approximates x (fun _ => f) f :=
  ⟨hf, fun _ => hf, fun _ _ => le_rfl, fun _ _ => Eventually.of_forall fun _ => rfl⟩

theorem approximates_excise {f : RealTest} (hf : HasCompactSupport ⇑f) :
    Approximates x (fun j => excise x j f hf) f :=
  ⟨hf, fun j => excise_compact x j f hf, fun j => excise_le x j f hf,
    fun _ hy => excise_eventually hy f hf⟩

private theorem ae_avoid (n : ℕ) (x : Point 2) :
    ∀ᵐ y : Config 2 n, ∀ i, y i ≠ x := by
  refine ae_all_iff.mpr fun i => ?_
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure (Point 2))) i).ae
    (volume.ae_ne x)

theorem mixed_tendsto (h : RepresentsCompactMoments μ K) (l : Fin n → Fin 2)
    {g : ℕ → Fin n → RealTest} {f : Fin n → RealTest}
    (hg : ∀ i, Approximates x (fun j => g j i) (f i)) :
    Tendsto (fun j => mixedMoment μ (fun i => componentTest (l i) (g j i)))
      atTop (𝓝 (mixedMoment μ (fun i => componentTest (l i) (f i)))) := by
  have hf := h n l f fun i => (hg i).compact
  have ht (j) := h n l (g j) fun i => (hg i).support j
  simp_rw [fun j => (ht j).2, hf.2]
  refine tendsto_integral_of_dominated_convergence
    (fun y => ‖K n l y * ∏ i, f i (y i)‖) (fun j => (ht j).1.aestronglyMeasurable)
    hf.1.norm (fun j => Eventually.of_forall fun y => ?_) ?_
  · simp only [norm_mul, Real.norm_eq_abs, Finset.abs_prod]
    exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      (fun i _ => (hg i).bound j _)) (abs_nonneg _)
  · filter_upwards [ae_avoid n x] with y hy
    refine tendsto_const_nhds.congr' ?_
    have he : ∀ᶠ j in atTop, ∀ i, g j i (y i) = f i (y i) :=
      eventually_all.mpr fun i => (hg i).eventually _ (hy i)
    filter_upwards [he] with j hj
    simp only [hj]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
