module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Limit.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Replace.Reading

/-!
# Algebraic properties of a joint limit

Every algebraic identity of the lattice insertions passes to a limit of
the joint words at distinct points. This gives linearity in each
polarization, symmetry under permutations, and the symmetric traceless
form of the tensor slots.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Limit

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Stress (position)
open Stress.Fixed Stress.Fixed.Construction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {U : LocalTensor} {a : ℕ → Spacing} {G : Mixed} {n : ℕ} {b : Spacing}

theorem observable_bounded (hU : IsLocalTensor ν U) (z : Spacing → Spacing) (b : Spacing)
    (l : Label) (p : Site) : IsBoundedObservable (observable z U b l p) := by
  cases l with
  | inl l => exact .of_continuous (Current.Lattice.Replace.continuous_observable z b l p)
  | inr A =>
    obtain ⟨c, hc⟩ := hU.bounded
    have he (i j : Fin 3) : IsBoundedObservable fun σ : SpinConfiguration 2 =>
        A i j * U (fun x => σ (p + x)) i j :=
      (IsBoundedObservable.translate (X := fun σ => U σ i j)
        ⟨hU.measurable i j, c, fun σ => hc σ i j⟩ p).smul (A i j)
    exact (IsBoundedObservable.sum _ fun i =>
      IsBoundedObservable.sum _ fun j => he i j).smul (b.val⁻¹ ^ 3)

theorem word_integrable (hU : IsLocalTensor ν U) (z : Spacing → Spacing) (b : Spacing)
    (l : Fin n → Label) (p : Fin n → Site) :
    Integrable (fun σ => ∏ i, observable z U b (l i) (p i) σ) ν.toMeasure :=
  (IsBoundedObservable.prod (fun i => observable z U b (l i) (p i))
    fun i => observable_bounded hU z b (l i) (p i)).integrable ν

/-- Separate one chosen slot from the product. -/
theorem word_update (l : Fin n → Label) (i : Fin n) (q : Label) (p : Fin n → Site)
    (σ : SpinConfiguration 2) :
    ∏ j, observable z U b (Function.update l i q j) (p j) σ =
      observable z U b q (p i) σ * ∏ j ∈ Finset.univ.erase i, observable z U b (l j) (p j) σ := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

/-- Two label words with the same lattice observables have one limit. -/
theorem IsLimit.congr (hG : IsLimit ν z U a G) (ha : Vanishing a) {l l' : Fin n → Label}
    (h : ∀ b i p σ, observable z U b (l i) p σ = observable z U b (l' i) p σ)
    {x : Config 2 n} (hx : Function.Injective x) : G n l x = G n l' x := by
  refine tendsto_nhds_unique (hG.tendsto l hx (cells ha x))
    ((hG.tendsto l' hx (cells ha x)).congr fun k => ?_)
  exact integral_congr_ae (.of_forall fun σ =>
    Finset.prod_congr rfl fun i _ => (h (a k) i _ σ).symm)

/-- A vanishing insertion gives a vanishing limit. -/
theorem IsLimit.vanish (hG : IsLimit ν z U a G) (ha : Vanishing a) {l : Fin n → Label}
    (i : Fin n) (h : ∀ b p σ, observable z U b (l i) p σ = 0)
    {x : Config 2 n} (hx : Function.Injective x) : G n l x = 0 := by
  refine tendsto_nhds_unique (hG.tendsto l hx (cells ha x))
    (tendsto_const_nhds.congr fun k => ?_)
  refine (integral_eq_zero_of_ae (.of_forall fun σ => ?_)).symm
  exact Finset.prod_eq_zero (Finset.mem_univ i) (h (a k) _ σ)

/-- Linear families of insertions have linear limits, one slot at a time. -/
theorem IsLimit.linear (hG : IsLimit ν z U a G) (ha : Vanishing a) (hU : IsLocalTensor ν U)
    {V : Type*} [AddCommMonoid V] [Module ℝ V] {f : V → Label}
    (hf : ∀ b p σ, IsLinearMap ℝ fun v => observable z U b (f v) p σ)
    (l : Fin n → Label) (i : Fin n) {x : Config 2 n} (hx : Function.Injective x) :
    IsLinearMap ℝ fun v => G n (Function.update l i (f v)) x := by
  have ht (v : V) := hG.tendsto (Function.update l i (f v)) hx (cells ha x)
  constructor
  · intro v w
    refine tendsto_nhds_unique (ht (v + w)) (((ht v).add (ht w)).congr fun k => ?_)
    rw [latticeCorrelation, latticeCorrelation, latticeCorrelation,
      ← integral_add (word_integrable hU _ _ _ _) (word_integrable hU _ _ _ _)]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [word_update, (hf _ _ _).map_add, add_mul]
  · intro c v
    refine tendsto_nhds_unique (ht (c • v)) (((ht v).const_mul c).congr fun k => ?_)
    rw [latticeCorrelation, latticeCorrelation, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [word_update, (hf _ _ _).map_smul, smul_eq_mul, mul_assoc]

theorem IsLimit.permute (hG : IsLimit ν z U a G) (ha : Vanishing a) (l : Fin n → Label)
    {x : Config 2 n} (hx : Function.Injective x) (π : Equiv.Perm (Fin n)) :
    G n (l ∘ π) (x ∘ π) = G n l x := by
  have hc := cells ha x
  have hp : Tendsto (fun k => position (a k) ∘ ((Scaling.Collision.cell (a k) ∘ x) ∘ π)) atTop
      (𝓝 (x ∘ π)) := tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mp hc (π j)
  refine tendsto_nhds_unique (hG.tendsto (l ∘ π) (hx.comp π.injective) hp)
    ((hG.tendsto l hx hc).congr fun k => ?_)
  refine integral_congr_ae (.of_forall fun σ => ?_)
  exact (Equiv.prod_comp π fun j =>
    observable z U (a k) (l j) ((Scaling.Collision.cell (a k) ∘ x) j) σ).symm

theorem spin_linear (b : Spacing) (p : Site) (σ : SpinConfiguration 2) :
    IsLinearMap ℝ fun v : Current.SpinVector => observable z U b (.inl (.inl v)) p σ := by
  constructor
  · intro v w
    simp only [observable, Current.observable, spinValue, Pi.add_apply, add_mul,
      Finset.sum_add_distrib, mul_add]
  · intro c v
    simp only [observable, Current.observable, spinValue, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem axial_linear (b : Spacing) (p : Site) (σ : SpinConfiguration 2) :
    IsLinearMap ℝ fun v : Point 2 => observable z U b (axial v) p σ := by
  constructor
  · intro v w
    simp only [axial, observable, Current.observable, Pi.add_apply, add_mul,
      Finset.sum_add_distrib, mul_add]
  · intro c v
    simp only [axial, observable, Current.observable, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem tensor_linear (b : Spacing) (p : Site) (σ : SpinConfiguration 2) :
    IsLinearMap ℝ fun A : Frame 2 => observable z U b (.inr A) p σ := by
  constructor
  · intro A D
    simp only [observable, tensorValue, Matrix.add_apply, add_mul, Finset.sum_add_distrib,
      mul_add]
  · intro c A
    simp only [observable, tensorValue, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The local tensor is symmetric at every configuration. -/
theorem tensor_transpose (hU : IsLocalTensor ν U) (b : Spacing) (A : Frame 2) (p : Site)
    (σ : SpinConfiguration 2) :
    observable z U b (.inr A.transpose) p σ = observable z U b (.inr A) p σ := by
  simp only [observable, tensorValue]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.transpose_apply, (hU.symmetric _).apply i j]

theorem tensor_trace (hU : IsLocalTensor ν U) (b : Spacing) (p : Site)
    (σ : SpinConfiguration 2) : observable z U b (.inr 1) p σ = 0 := by
  have h := hU.traceless fun x => σ (p + x)
  simp only [observable, tensorValue, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [show (∑ i, U (fun x => σ (p + x)) i i) = 0 from h, mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Limit
end
