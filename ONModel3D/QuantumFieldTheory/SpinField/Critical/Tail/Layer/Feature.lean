module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer.Blocks
public import ONModel3D.StatisticalMechanics.DotKernel

/-! A finite real feature expansion of a block of cross-layer edges.
Index each term by an ordered list of coordinates. Grouping these lists
by multiplicity gives the multi-index expansion in continuity/tail.md.
The existing exponential series converges in the uniform norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer

open Filter MeasureTheory StatisticalMechanics
open scoped Topology InnerProductSpace

open Matrix

variable {X J : Type} [TopologicalSpace X] {n m M : ℕ} {β : ℝ}

abbrev Index (J : Type) (M : ℕ) := Σ n : Fin M, Fin n.val → J

def coefficient (β : ℝ) (n : ℕ) := Real.sqrt ((n.factorial : ℝ)⁻¹ * β^n)

theorem coefficient_sq (hβ : 0 < β) (n : ℕ) :
    coefficient β n ^ 2 = (n.factorial : ℝ)⁻¹ * β^n := Real.sq_sqrt (by positivity)

theorem coefficient_pos (hβ : 0 < β) (n : ℕ) : 0 < coefficient β n :=
  Real.sqrt_pos.mpr (by positivity)

def monomial (c : J → C(X,ℝ)) (w : Fin n → J) : C(X,ℝ) := ∏ i, c (w i)

def term (β : ℝ) (c : J → C(X,ℝ)) (w : Fin n → J) : C(X,ℝ) :=
  coefficient β n • monomial c w

theorem term_apply (β : ℝ) (c : J → C(X,ℝ)) (w : Fin n → J) (x : X) :
    term β c w x = coefficient β n * ∏ i, c (w i) x := by
  simp only [term,monomial,ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.prod_apply]

def feature (β : ℝ) (c : J → C(X,ℝ)) (M : ℕ) (x : X) (i : Index J M) :=
  term β c i.2 x

theorem continuous_feature (β : ℝ) (c : J → C(X,ℝ)) (M : ℕ) :
    Continuous (feature β c M) :=
  continuous_pi fun i => (term β c i.2).continuous

variable [Fintype J] [CompactSpace X]

def partialKernel (β : ℝ) (c : J → C(X,ℝ)) (M : ℕ) : C(X,C(X,ℝ)) :=
  ∑ n ∈ Finset.range M, ((n.factorial:ℝ)⁻¹ * β^n) • DotKernel.gram c ^ n

theorem partialKernel_tendsto (β : ℝ) (c : J → C(X,ℝ)) :
    Tendsto (partialKernel β c) atTop (𝓝 (DotKernel.exponential β c)) :=
  (DotKernel.exponential_series β c).tendsto_sum_nat

theorem degree (hβ : 0 < β) (c : J → C(X,ℝ)) (n : ℕ) (x y : X) :
    ∑ w : Fin n → J, term β c w x * term β c w y =
      (((n.factorial:ℝ)⁻¹ * β^n) • DotKernel.gram c ^ n) x y := by
  have hh : (∑ j, c j x * c j y) ^ n =
      ∑ w : Fin n → J, (∏ i, c (w i) x) * ∏ i, c (w i) y := by
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Finset.prod_mul_distrib]
      using Fintype.prod_sum (fun (_ : Fin n) (j : J) => c j x * c j y)
  simp only [ContinuousMap.smul_apply,ContinuousMap.pow_apply,smul_eq_mul,DotKernel.gram_apply,hh,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [term_apply,term_apply,← coefficient_sq hβ n]
  ring

theorem partialKernel_apply (hβ : 0 < β) (c : J → C(X,ℝ)) (M : ℕ) (x y : X) :
    partialKernel β c M x y = feature β c M x ⬝ᵥ feature β c M y := by
  rw [partialKernel,Finset.sum_range,dotProduct,Fintype.sum_sigma]
  simp only [ContinuousMap.sum_apply,feature,degree hβ]

variable [DecidableEq J]

def select (w : Fin n → J) (h : n < M) : Index J M → ℝ :=
  Pi.single (⟨⟨n,h⟩,w⟩ : Index J M) 1

theorem size_select (w : Fin n → J) (h : n < M) : size (select w h) = 1 := by
  unfold size select
  rw [Finset.sum_eq_single (⟨⟨n,h⟩,w⟩ : Index J M)]
  · simp
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi]
    norm_num
  · simp

omit [CompactSpace X] in
theorem dot_select (β : ℝ) (c : J → C(X,ℝ)) (w : Fin n → J) (h : n < M) (x : X) :
    feature β c M x ⬝ᵥ select w h = term β c w x := by
  rw [select,dotProduct_single,mul_one]
  rfl

theorem link_identity (hβ : 0 < β) (c : J → C(X,ℝ)) (M : ℕ) (x y : X) :
    link (feature β c M) 1 x y = partialKernel β c M x y := by
  rw [link,one_mulVec,partialKernel_apply hβ]

theorem link_select (hβ : 0 < β) (c : J → C(X,ℝ))
    (p : Fin n → J) (q : Fin m → J) (hp : n < M) (hq : m < M)
    (t : ℝ) (x y : X) :
    link (feature β c M) (twist (select p hp) (select q hq) t) x y =
      partialKernel β c M x y + t * (term β c p x * term β c q y - term β c q x * term β c p y) := by
  rw [link,twist_pair,partialKernel_apply hβ,dot_select,dot_select,dot_select,dot_select]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer
end
