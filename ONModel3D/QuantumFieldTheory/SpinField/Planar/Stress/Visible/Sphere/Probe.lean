module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Sphere.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Project

/-! Limits for finite combinations against the original magnetic law.
No uniform estimate in the number of words is needed before taking
the limit of the reflected square. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Sphere

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Insertion.Radial
open scoped Topology InnerProductSpace ContDiff

open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open NonGaussian
open QFTInfra.LatticeMaximalCorrelation (axisReflection Normal IsLocalL2)

variable {ρ Δ p : ℝ} {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {c : Part} {n : ℕ → ℕ} {Z : Gap.Local c n} {m : ℕ}
    {ι : Type} [Fintype ι] {X : Observable} {t : ℤ}

theorem probe_bounded (z : Spacing → Spacing) (k : ℕ)
    (a : ι → PlaneWord ρ) (w : ι → ℝ) : IsBoundedObservable (probe z k a w) :=
  IsBoundedObservable.sum (fun i σ => w i * sample z k (a i) σ)
    (fun i => (sample_bounded z k (a i)).smul _)

theorem probe_above (hρ : 0 < ρ) (z : Spacing → Spacing)
    (a : ι → PlaneWord ρ) (w : ι → ℝ) :
    ∀ᶠ k in atTop, ∃ A : Set Site, A.Finite ∧ A ⊆ {x | level ρ k ≤ 2 * x 0} ∧
      DependsOn (probe z k a w) A := by
  filter_upwards [eventually_all.mpr (fun i => sites_above hρ (a i))] with k hk
  refine ⟨⋃ i, Set.range (sites k (a i)), Set.finite_iUnion (fun i => Set.finite_range _),
    ?_, ?_⟩
  · intro y hy
    obtain ⟨i, j, rfl⟩ := Set.mem_iUnion.mp hy
    exact hk i j
  · intro σ τ he
    refine Finset.sum_congr rfl fun i _ => congrArg (w i * ·) ?_
    unfold sample spinWord
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [he _ (Set.mem_iUnion.mpr ⟨i, Set.mem_range_self j⟩)]

theorem probe_square (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (k : ℕ) (a : ι → PlaneWord ρ) (w : ι → ℝ) :
    mirrorSquare ν (level ρ k) (probe z k a w) =
      ∑ i, ∑ j, w i * w j * samplePair ν z k (a i) (a j) := by
  let θ := axisReflection 0 (level ρ k)
  let F (i j : ι) : Observable :=
    fun σ => sample z k (a i) (σ ∘ θ) * sample z k (a j) σ
  have hi (i j : ι) : Integrable (F i j) ν.toMeasure :=
    (((sample_bounded z k (a i)).reindex θ).mul (sample_bounded z k (a j))).integrable ν
  have he (σ : SpinConfiguration 2) :
      probe z k a w σ * probe z k a w (σ ∘ θ) =
        ∑ i, ∑ j, w i * w j * F i j σ := by
    rw [mul_comm, probe, probe, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by unfold F; ring
  change (∫ σ, probe z k a w σ * probe z k a w (σ ∘ θ) ∂ν.toMeasure) = _
  simp only [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _
    fun j _ => (hi i j).const_mul (w i * w j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => (hi i j).const_mul (w i * w j))]
  simp only [integral_const_mul]
  rfl

theorem probe_square_limit (hm : ∀ m, HasSpinKernelLimit ν z K m)
    (hρ : 0 < ρ) (a : ι → PlaneWord ρ) (w : ι → ℝ) :
    Tendsto (fun k => mirrorSquare ν (level ρ k) (probe z k a w)) atTop
      (𝓝 (∑ i, ∑ j, w i * w j * planePair K ρ (a i) (a j))) := by
  simp only [probe_square]
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (samplePair_limit hm hρ (a i) (a j)).const_mul _

theorem probe_pairing (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hX : IsBoundedObservable X) (z : Spacing → Spacing)
    (k : ℕ) (a : ι → PlaneWord ρ) (w : ι → ℝ) :
    Gap.pairing ν X (probe z k a w) = ∑ i, w i * Gap.pairing ν X (sample z k (a i)) := by
  have hi (i : ι) := (hX.mul (sample_bounded z k (a i))).integrable ν
  simp only [Gap.pairing, probe, Finset.mul_sum, mul_left_comm _ (w _)]
  rw [integral_finsetSum _ (fun i _ => (hi i).const_mul (w i))]
  simp only [integral_const_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Sphere
end
