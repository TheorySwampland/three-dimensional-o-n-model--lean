module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Sphere.Cauchy
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis

/-! Symmetry and nonnegativity of the continuum plane Gram form
follow from the same sampled words. The plane may have any fixed
positive height. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Sphere

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Insertion.Radial
open scoped Topology InnerProductSpace ContDiff

open Construction Construction.ContactGrid NonGaussian
open QFTInfra.LatticeMaximalCorrelation (axisReflection Normal IsLocalL2)

variable {ρ : ℝ} {K : Kernel 2} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {z : Spacing → Spacing} {ι : Type} [Fintype ι]

theorem plane_nonneg (hν : IsFreeBoundaryState betaChi ν)
    (hm : ∀ m, HasSpinKernelLimit ν z K m) (hρ : 0 < ρ)
    (a : ι → PlaneWord ρ) (w : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, w i * w j * planePair K ρ (a i) (a j) := by
  refine ge_of_tendsto (probe_square_limit hm hρ a w) ?_
  filter_upwards [probe_above hρ z a w] with k hk
  obtain ⟨A,hA,hp,hd⟩ := hk
  have hl : IsLocalL2 ν.toMeasure A (probe z k a w) := by
    obtain ⟨hmeas, C, hC⟩ := probe_bounded z k a w
    exact ⟨hmeas, MemLp.of_bound hmeas.aestronglyMeasurable C
      (.of_forall fun σ => (Real.norm_eq_abs _).trans_le (hC σ)), hd⟩
  have h := Dipole.Reflection.scalar_nonneg (Threshold.reflected hν).1
    (Normal.axis 0) (k := level ρ k) hA (.inr hp) hl
  rw [Normal.axis_mirror] at h
  exact h

private theorem sample_symm (hν : IsFreeBoundaryState betaChi ν)
    (z : Spacing → Spacing) (k : ℕ) (a b : PlaneWord ρ) :
    samplePair ν z k a b = samplePair ν z k b a := by
  let θ := (Normal.axis 0).mirror (level ρ k)
  let T := fun σ : SpinConfiguration 2 => σ ∘ θ
  have ht : MeasurePreserving T ν.toMeasure ν.toMeasure :=
    (Normal.axis 0).mirror_preserving (Threshold.reflected hν).1 _
  have hi : Function.Involutive T :=
    fun σ => funext fun x => congrArg σ ((Normal.axis 0).mirror_involutive _ x)
  let e : SpinConfiguration 2 ≃ᵐ SpinConfiguration 2 :=
    ⟨Function.Involutive.toPerm T hi, ht.measurable, ht.measurable⟩
  have he := ht.integral_comp e.measurableEmbedding
    (fun σ => sample z k b (T σ) * sample z k a σ)
  rw [samplePair, samplePair, ← Normal.axis_mirror]
  refine Eq.trans ?_ he
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  change sample z k a (T σ) * sample z k b σ = sample z k b (T (T σ)) * sample z k a (T σ)
  rw [hi σ, mul_comm]

theorem plane_symm (hν : IsFreeBoundaryState betaChi ν)
    (hm : ∀ m, HasSpinKernelLimit ν z K m) (hρ : 0 < ρ) (a b : PlaneWord ρ) :
    planePair K ρ a b = planePair K ρ b a :=
  tendsto_nhds_unique (samplePair_limit hm hρ a b)
    ((samplePair_limit hm hρ b a).congr fun k => sample_symm hν z k b a)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Sphere
end
