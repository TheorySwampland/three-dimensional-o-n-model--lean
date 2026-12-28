module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Splitting

/-!
# Smoothness and linearity of the mixed kernel

The polarization of one argument enters through its coordinates only.
Polarizations of selected arguments can be expanded in the basis while
the remaining labels are kept.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Stress Stress.Geometry Stress.Insertion Stress.Insertion.Radial
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction
open scoped RealInnerProductSpace
open Metric Function Filter
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S₀ : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}
    {B : ℝ} {n : ℕ}

theorem kernel_smooth (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (h : IsConformalScalingLimit ν S₀ z μ M W K Δ) (ht : Current.BoundedTwist) (B : ℝ)
    (n : ℕ) (l : Fin n → Label) :
    ContDiffOn ℝ ∞ (kernel K Δ B n l) {x | Injective x} := by
  intro x hx
  refine ContDiffAt.contDiffWithinAt (ContDiffAt.sum fun b _ => contDiffAt_const.mul ?_)
  let e := Equiv.sumCompl fun i => (b i).isRight = true
  let E : Config 2 n →L[ℝ] ({i : Fin n // (b i).isRight = true} ⊕
      {i : Fin n // ¬ (b i).isRight = true} → Point 2) :=
    ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (e k)
  exact (value_smooth hν hS h ht B _ (fun c => radius_axis _)
    (Injective.comp hx e.injective)).comp x E.contDiff.contDiffAt

private theorem component_product (l : Fin n → Label) (i : Fin n) (a : Label) (b : Fin n → Symbol) :
    (∏ k, component (update l i a k) (b k)) =
      component a (b i) * ∏ k : {k // k ≠ i}, component (l k.val) (b k.val) := by
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, update_self]
  exact congrArg _ (Finset.prod_congr rfl fun k _ => by rw [update_of_ne k.2])

theorem kernel_linear_spin (K : Kernel 2) (Δ B : ℝ) (l : Fin n → Label) (x : Config 2 n)
    (i : Fin n) : IsLinearMap ℝ fun v : SpinVector => kernel K Δ B n (update l i (.inl v)) x := by
  constructor
  · intro v w
    simp only [kernel, component_product, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h : component (.inl (v + w)) (b i) = component (.inl v) (b i) + component (.inl w) (b i) := by
      cases b i <;> simp [component]
    rw [h]
    ring
  · intro c v
    simp only [kernel, component_product, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h : component (.inl (c • v)) (b i) = c * component (.inl v) (b i) := by
      cases b i <;> simp [component]
    rw [h]
    ring

theorem kernel_linear_vector (K : Kernel 2) (Δ B : ℝ) (l : Fin n → Label) (x : Config 2 n)
    (i : Fin n) (a : Unit) :
    IsLinearMap ℝ fun v : Point 2 => kernel K Δ B n (update l i (.inr (a, v))) x := by
  constructor
  · intro v w
    simp only [kernel, component_product, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h : component (.inr (a, v + w)) (b i) =
        component (.inr (a, v)) (b i) + component (.inr (a, w)) (b i) := by
      cases b i <;> simp [component]
    rw [h]
    ring
  · intro c v
    simp only [kernel, component_product, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h : component (.inr (a, c • v)) (b i) = c * component (.inr (a, v)) (b i) := by
      cases b i <;> simp [component]
    rw [h]
    ring

/-- The polarization of a basis symbol. -/
def basisLabel : Symbol → Label
  | .inl a => spin a
  | .inr i => vector i

theorem component_basis (a b : Symbol) :
    component (basisLabel a) b = if b = a then 1 else 0 := by
  rcases a with a | i
  · exact component_spin a b
  · rcases b with b | j
    · simp [component, basisLabel, vector]
    · simp [component, basisLabel, vector, axis, Pi.single_apply]

/-- A function of labels which reads only their coordinates. -/
def Expands (F : (Fin n → Label) → ℝ) : Prop :=
  ∀ l, F l = ∑ b : Fin n → Symbol, (∏ i, component (l i) (b i)) * F (basisLabel ∘ b)

private theorem expands_of {F : (Fin n → Label) → ℝ} {c : (Fin n → Symbol) → ℝ}
    (hF : ∀ l, F l = ∑ b : Fin n → Symbol, (∏ i, component (l i) (b i)) * c b) : Expands F := by
  intro l
  have hc (b : Fin n → Symbol) : F (basisLabel ∘ b) = c b := by
    rw [hF, Finset.sum_eq_single b]
    · simp [component_basis]
    · intro d _ hd
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hd
      rw [Finset.prod_eq_zero (Finset.mem_univ i), zero_mul]
      rw [comp_apply, component_basis, ite_eq_right hi]
    · simp
  rw [hF]
  exact Finset.sum_congr rfl fun b _ => by rw [hc]

private theorem sum_cons (a : Label) (l : Fin n → Label) (g : (Fin (n+1) → Symbol) → ℝ) :
    (∑ b, (∏ i, component ((Fin.cons a l : Fin (n+1) → Label) i) (b i)) * g b) =
      ∑ b : Fin n → Symbol, (∏ i, component (l i) (b i)) *
        ∑ s, component a s * g (Fin.cons s b) := by
  rw [← (Fin.consEquiv fun _ : Fin (n+1) => Symbol).sum_comp, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have he : Fin.consEquiv (fun _ : Fin (n+1) => Symbol) (s, b) = Fin.cons s b := rfl
  rw [he, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

/-- Expand all labels except the first. -/
theorem kernel_tail (K : Kernel 2) (Δ B : ℝ) (a : Label) (x : Config 2 (n+1)) :
    Expands fun l : Fin n → Label => kernel K Δ B (n+1) (Fin.cons a l) x :=
  expands_of fun l => sum_cons a l fun b => basisKernel K Δ B b x

/-- Expand all labels except the first two. -/
theorem kernel_tail_two (K : Kernel 2) (Δ B : ℝ) (a c : Label) (x : Config 2 (n+2)) :
    Expands fun l : Fin n → Label => kernel K Δ B (n+2) (Fin.cons a (Fin.cons c l)) x :=
  expands_of fun l => (sum_cons a (Fin.cons c l) fun b => basisKernel K Δ B b x).trans
    (sum_cons c l fun b => ∑ s, component a s * basisKernel K Δ B (Fin.cons s b) x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple
end
