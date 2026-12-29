module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Compact.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound.Expansion

/-!
# The lattice insertions of the joint theory

Spin components, bond currents and a fixed local tensor are tame
insertions. For the tensor the only additional information is a decay
of its predictions with the inverse cube of the radius. A joint lattice
correlation is the product of these insertions.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Compact

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Gap.Screen.Flow (atom_shift)
open Current.Lattice.Bound (base base_bounded base_support base_prediction boundedPrediction
  observable_expansion)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {a : ℕ → Spacing}
    {U : LocalTensor} {n : ℕ}

/-- The physical insertion with a given label at the origin. -/
def insertion (z : Spacing → Spacing) (U : LocalTensor) (a : Spacing) (l : Label) : Observable :=
  fun σ => Joint.observable z U a l 0 σ

theorem observable_insertion (z : Spacing → Spacing) (U : LocalTensor) (a : Spacing) (l : Label)
    (p : Site) (σ : SpinConfiguration 2) :
    Joint.observable z U a l p σ = insertion z U a l (QFTInfra.LatticeMaximalCorrelation.translate p σ) := by
  match l with
  | .inl (.inl v) =>
    simp [insertion, Joint.observable, Current.observable, spinValue,
      QFTInfra.LatticeMaximalCorrelation.translate]
  | .inl (.inr (_, u)) =>
    simp only [insertion, Joint.observable, Current.observable]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← congrFun (atom_shift i p) σ]
    rfl
  | .inr Q =>
    simp [insertion, Joint.observable, tensorValue, QFTInfra.LatticeMaximalCorrelation.translate]

/-- Every joint correlation is a word of insertions at the marked sites. -/
theorem latticeCorrelation_word (ν : ProbabilityMeasure (SpinConfiguration 2))
    (z : Spacing → Spacing) (U : LocalTensor) (a : Spacing) (l : Fin n → Label)
    (p : Fin n → Site) : latticeCorrelation ν (Joint.observable z U) a l p =
      Transfer.productWord ν (fun i => insertion z U a (l i)) p := by
  simp only [latticeCorrelation, observable_insertion]
  rfl

/-- The entries of a local tensor lose the inverse cube of the radius. -/
def TensorBound (U : LocalTensor) : Prop :=
  ∃ C : ℝ, ∃ q₀ : ℕ, ∀ i j : Fin 3, ∀ q : ℕ, q₀ ≤ q →
    (q : ℝ) ^ 3 * prediction (fun σ => U σ i j) q ≤ C

/-- The two spin components, the three bonds and the nine entries of the
local tensor. -/
abbrev Basis : Type := Current.Lattice.Bound.Base ⊕ (Fin 3 × Fin 3)

/-- The basic insertions at the origin, in physical units. -/
def basic (z : Spacing → Spacing) (U : LocalTensor) (a : Spacing) : Basis → Observable
  | .inl b => base z a b
  | .inr (i, j) => (a.val⁻¹ ^ 3) • fun σ => U σ i j

/-- The coefficients of a polarized label. -/
def coefficient : Label → Basis → ℝ
  | .inl l, .inl b => Current.Lattice.Bound.weight l b
  | .inr Q, .inr (i, j) => Q i j
  | _, _ => 0

theorem insertion_expansion (z : Spacing → Spacing) (U : LocalTensor) (a : Spacing) (l : Label) :
    insertion z U a l = ∑ b : Basis, coefficient l b • basic z U a b := by
  funext σ
  rw [Fintype.sum_sum_type, Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
  cases l with
  | inl l =>
    have ht : QFTInfra.LatticeMaximalCorrelation.translate 0 σ = σ := by
      funext x
      simp [QFTInfra.LatticeMaximalCorrelation.translate]
    have he := observable_expansion z a l 0 σ
    change _ = ∑ b, _ * base z a b (QFTInfra.LatticeMaximalCorrelation.translate 0 σ) at he
    rw [ht] at he
    simpa only [coefficient, basic, Pi.smul_apply, smul_eq_mul, zero_mul, Finset.sum_const_zero,
      add_zero] using! he
  | inr Q =>
    simp only [coefficient, zero_mul, Finset.sum_const_zero, zero_add, insertion,
      Joint.observable, tensorValue, basic, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem tame_basic (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hU : IsLocalTensor ν U) (hT : TensorBound U)
    (ha : Vanishing a) (b : Basis) : Tame a (fun k => basic z U (a k) b) := by
  have h₀ : Tendsto (fun k => (a k).val) atTop (𝓝 0) := ha
  match b with
  | .inl b =>
    refine ⟨fun k => base_bounded z (a k) b, ⟨fun _ => 1, ?_, fun k => base_support z (a k) b⟩,
      fun ρ p hρ hp => ?_⟩
    · simpa only [Nat.cast_one, mul_one] using h₀
    obtain ⟨E, _, hE⟩ := base_prediction hν hS h Current.bounded_twist
      (boundedPrediction hν Current.bounded_twist) ha hρ hp b
    exact ⟨E, hE⟩
  | .inr (i, j) =>
    refine ⟨fun k => ?_, ?_, fun ρ p hρ hp => ?_⟩
    · obtain ⟨c, hc⟩ := hU.bounded
      exact IsBoundedObservable.smul ⟨hU.measurable i j, c, fun σ => hc σ i j⟩ _
    · obtain ⟨r, hr⟩ := hU.support
      refine ⟨fun _ => r, by simpa only [zero_mul] using h₀.mul_const (r : ℝ),
        fun k σ τ he => ?_⟩
      simp only [basic, Pi.smul_apply, hr σ τ fun x hx => he x (Finset.mem_coe.mpr hx)]
    obtain ⟨C, q₀, hC⟩ := hT
    refine ⟨|C| / (ρ / 2) ^ 3, ?_⟩
    filter_upwards [hp.eventually_const_le (half_lt_self hρ),
      (tendsto_radius_steps ha hρ hp).eventually_ge_atTop q₀] with k hk hq
    have ha' : 0 < (a k).val := (a k).property
    have hn := prediction_nonneg (fun σ => U σ i j) (p k)
    rw [basic, prediction_smul, abs_of_nonneg (by positivity), le_div_iff₀ (by positivity)]
    calc
      _ ≤ (a k).val⁻¹ ^ 3 * prediction (fun σ => U σ i j) (p k) * ((a k).val * p k) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hk 3) (by positivity)
      _ = (p k : ℝ) ^ 3 * prediction (fun σ => U σ i j) (p k) := by field_simp
      _ ≤ _ := (hC i j (p k) hq).trans (le_abs_self C)

/-- Every label of the joint theory is a tame insertion. -/
theorem tame_joint (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hU : IsLocalTensor ν U) (hT : TensorBound U)
    (ha : Vanishing a) (l : Label) : Tame a (fun k => insertion z U (a k) l) := by
  simp only [insertion_expansion]
  exact Tame.sum _ fun b _ => (tame_basic hν hS h hU hT ha b).smul _

/-- Expand all polarizations of a word at the same time. -/
theorem latticeCorrelation_basic (hU : IsLocalTensor ν U) (z : Spacing → Spacing) (a : Spacing)
    (l : Fin n → Label) (p : Fin n → Site) : latticeCorrelation ν (Joint.observable z U) a l p =
      ∑ b : Fin n → Basis, (∏ i, coefficient (l i) (b i)) *
        Transfer.productWord ν (fun i => basic z U a (b i)) p := by
  have hb (b : Basis) : IsBoundedObservable (basic z U a b) := by
    match b with
    | .inl b => exact base_bounded z a b
    | .inr (i, j) =>
      obtain ⟨c, hc⟩ := hU.bounded
      exact IsBoundedObservable.smul ⟨hU.measurable i j, c, fun σ => hc σ i j⟩ _
  have hi (b : Fin n → Basis) : Integrable (fun σ => ∏ i, basic z U a (b i)
      (QFTInfra.LatticeMaximalCorrelation.translate (p i) σ)) ν.toMeasure :=
    (IsBoundedObservable.prod (fun i σ => basic z U a (b i)
      (QFTInfra.LatticeMaximalCorrelation.translate (p i) σ))
      (fun i => (hb (b i)).translate _)).integrable _
  have he (σ : SpinConfiguration 2) : ∏ i, insertion z U a (l i)
      (QFTInfra.LatticeMaximalCorrelation.translate (p i) σ) =
        ∑ b : Fin n → Basis, (∏ i, coefficient (l i) (b i)) * ∏ i, basic z U a (b i)
          (QFTInfra.LatticeMaximalCorrelation.translate (p i) σ) := by
    simp only [insertion_expansion, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Fintype.prod_sum, Finset.prod_mul_distrib]
  rw [latticeCorrelation_word]
  simp only [Transfer.productWord, he]
  rw [integral_finsetSum _ fun b _ => (hi b).const_mul _]
  exact Finset.sum_congr rfl fun b _ => integral_const_mul _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Compact
end
