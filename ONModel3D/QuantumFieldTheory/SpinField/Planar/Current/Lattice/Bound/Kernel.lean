module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Expansion

/-!
# Mixed kernels of currents and spins on a subsequence

Every vanishing sequence of spacings has a subsequence along which all
polarized correlations converge at distinct points, together with all
their forward differences. The limit is analytic and linear in every
polarization.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Stress.Fixed Stress.Fixed.Construction
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {a : ℕ → Spacing}
    {G : Mixed} {n : ℕ}

/-- G contains all separated limits along the given sequence of spacings.
The lattice centers may move, and all differences converge. -/
structure IsLimit (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (a : ℕ → Spacing) (G : Mixed) : Prop where
  analytic : ∀ n (l : Fin n → Label) (y : Config 2 n), Function.Injective y →
    AnalyticAt ℝ (G n l) y
  spin_linear : ∀ n (l : Fin n → Label) (x : Config 2 n) (i : Fin n),
    IsLinearMap ℝ fun v : SpinVector => G n (Function.update l i (.inl v)) x
  vector_linear : ∀ n (l : Fin n → Label) (x : Config 2 n) (i : Fin n),
    IsLinearMap ℝ fun u : Point 2 => G n (Function.update l i (.inr ((), u))) x
  converges : ∀ β : ℕ → ℕ, Tendsto β atTop atTop → ∀ n (l : Fin n → Label)
    (D : List (Fin n × Fin 3)), Difference.Converges (a ∘ β)
      (fun k => latticeCorrelation ν (observable z) (a (β k)) l) D 1
      (partialDerivatives D (G n l))

/-- Extend a kernel of the basic words by linearity in every label. -/
def polarize (H : BaseKernel) : Mixed :=
  fun n l x => ∑ b : Fin n → Base, (∏ i, weight (l i) (b i)) * H n b x

theorem polarize_linear {V : Type*} [AddCommMonoid V] [Module ℝ V] (H : BaseKernel)
    (f : V → Label) (hf : ∀ b, IsLinearMap ℝ fun v => weight (f v) b)
    (l : Fin n → Label) (x : Config 2 n) (i : Fin n) :
    IsLinearMap ℝ fun v => polarize H n (Function.update l i (f v)) x := by
  have he (v : V) (b : Fin n → Base) : ∏ j, weight (Function.update l i (f v) j) (b j) =
      weight (f v) (b i) * ∏ j ∈ Finset.univ.erase i, weight (l j) (b j) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  constructor
  · intro v w
    simp only [polarize, he, (hf _).map_add, add_mul, Finset.sum_add_distrib]
  · intro c v
    simp only [polarize, he, (hf _).map_smul, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem BaseLimit.isLimit {H : BaseKernel} (hH : BaseLimit ν z a H)
    (hc : ∀ {m : ℕ} (b : Fin m → Base), Difference.HasCharts a (fun k => baseWord ν z (a k) b))
    (ha : Vanishing a) : IsLimit ν z a (polarize H) := by
  have han n (l : Fin n → Label) (y : Config 2 n) (hy : Function.Injective y) :
      AnalyticAt ℝ (polarize H n l) y := by
    have hs := Finset.analyticAt_fun_sum (𝕜 := ℝ) Finset.univ
      (f := fun (b : Fin n → Base) x => (∏ i, weight (l i) (b i)) * H n b x) (c := y)
      fun b _ => analyticAt_const.mul (hH.analytic b hy)
    exact hs
  refine ⟨han, fun n l x i => ?_, fun n l x i => ?_, fun β hβ n l D => ?_⟩
  · refine polarize_linear H _ (fun b => ?_) l x i
    cases b with
    | inl j => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    | inr j => exact ⟨fun _ _ => (add_zero _).symm, fun c _ => (smul_zero c).symm⟩
  · refine polarize_linear H (fun u : Point 2 => (.inr ((), u) : Label)) (fun b => ?_) l x i
    cases b with
    | inl j => exact ⟨fun _ _ => (add_zero _).symm, fun c _ => (smul_zero c).symm⟩
    | inr j => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hA : Vanishing (a ∘ β) := ha.comp hβ
  have he (k : ℕ) : latticeCorrelation ν (observable z) (a (β k)) l = fun p =>
      ∑ b : Fin n → Base, (∏ i, weight (l i) (b i)) * baseWord ν z (a (β k)) b p :=
    funext (latticeCorrelation_expansion ν z (a (β k)) l)
  have h₀ : Difference.Converges (a ∘ β)
      (fun k => latticeCorrelation ν (observable z) (a (β k)) l) [] 1 (polarize H n l) := by
    intro x y hy hx
    simp only [he]
    rw [one_mul]
    refine tendsto_finsetSum _ fun b _ => ?_
    have ht := hH.converges hβ b [] x y hy hx
    rw [one_mul] at ht
    exact ht.const_mul _
  refine h₀.all hA (fun y hy => (han n l y hy).contDiffAt.contDiffWithinAt) (fun p I => ?_) D
  intro L hL hi
  choose C hC hb using fun b : Fin n → Base =>
    ((hc b).locallyBounded ha (p :: p :: I)) L hL hi
  refine ⟨∑ b : Fin n → Base, |∏ i, weight (l i) (b i)| * C b,
    Finset.sum_nonneg fun b _ => mul_nonneg (abs_nonneg _) (hC b), ?_⟩
  filter_upwards [hβ.eventually (eventually_all.mpr hb)] with k hk x hx
  rw [he, differences_expansion]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hk b x hx) (abs_nonneg _)

/-- Compactness for all numbers of currents and spins at once. -/
theorem exists_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist) (ha : Vanishing a) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ G : Mixed, IsLimit ν z (a ∘ φ) G := by
  have hp := boundedPrediction hν ht
  obtain ⟨φ, hφ, H, hH⟩ := exists_baseLimit hν hS h ht hp ha
  have hA : Vanishing (a ∘ φ) := ha.comp hφ.tendsto_atTop
  exact ⟨φ, hφ, polarize H, hH.isLimit (fun b => hasCharts hν hS h ht hp hA b) hA⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound
end
