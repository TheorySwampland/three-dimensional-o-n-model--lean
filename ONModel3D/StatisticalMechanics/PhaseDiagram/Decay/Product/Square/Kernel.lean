module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.ReflectionKernel
public import Mathlib.Analysis.Complex.Basic

/-! Finite sums of squares of continuous features on a compact space, the
kernels produced by the two copies in non-gaussianity/reconnect/product.md,
section on finite graphs. The exponential of such a kernel times another one
has a nonnegative double integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Square

open MeasureTheory
open scoped ComplexConjugate

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {k l : X → X → ℝ}

/-- A kernel that is a finite sum of products of one feature at both points. -/
def Split (k : X → X → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (g : ι → C(X,ℝ)), ∀ x y, k x y = ∑ a, g a x * g a y

namespace Split

theorem single {g : X → ℝ} (hg : Continuous g) : Split fun x y => g x * g y :=
  ⟨Unit,inferInstance,fun _ => ⟨g,hg⟩,fun x y => by simp⟩

theorem add (hk : Split k) (hl : Split l) : Split fun x y => k x y + l x y := by
  obtain ⟨ι,_,g,hg⟩ := hk
  obtain ⟨κ,_,h,hh⟩ := hl
  exact ⟨ι ⊕ κ,inferInstance,Sum.elim g h,fun x y => by simp [hg,hh]⟩

theorem mul (hk : Split k) (hl : Split l) : Split fun x y => k x y * l x y := by
  obtain ⟨ι,_,g,hg⟩ := hk
  obtain ⟨κ,_,h,hh⟩ := hl
  refine ⟨ι × κ,inferInstance,fun a => g a.1 * h a.2,fun x y => ?_⟩
  change k x y * l x y = _
  rw [hg,hh,Finset.sum_mul_sum,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    simp only [ContinuousMap.mul_apply]
    ring

theorem const {c : ℝ} (hc : 0 ≤ c) : Split fun _ _ : X => c := by
  have h := single (X := X) (continuous_const (y := Real.sqrt c))
  simpa only [Real.mul_self_sqrt hc] using h

theorem smul {c : ℝ} (hc : 0 ≤ c) (hk : Split k) : Split fun x y => c * k x y :=
  (const hc).mul hk

theorem sum {E : Type*} (s : Finset E) {K : E → X → X → ℝ} (h : ∀ e, Split (K e)) :
    Split fun x y => ∑ e ∈ s, K e x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (X := X) le_rfl
  | insert e s he hs => simpa only [Finset.sum_insert he] using (h e).add hs

theorem comp (hk : Split k) {r : Y → X} (hr : Continuous r) : Split fun x y => k (r x) (r y) := by
  obtain ⟨ι,_,g,hg⟩ := hk
  exact ⟨ι,inferInstance,fun a => (g a).comp ⟨r,hr⟩,fun x y => hg _ _⟩

theorem pair {F : X → ℂ} (hF : Continuous F) : Split fun x y => (F x * conj (F y)).re := by
  have h := (single (Complex.continuous_re.comp hF)).add (single (Complex.continuous_im.comp hF))
  simpa only [Complex.mul_re,Complex.conj_re,Complex.conj_im,mul_neg,sub_neg_eq_add,
    Function.comp_apply] using h

variable [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  (ρ : Measure X) [IsFiniteMeasure ρ]

theorem integral_nonneg [SecondCountableTopology X] (hk : Split k) (hl : Split l) :
    0 ≤ ∫ x, ∫ y, l x y * Real.exp (k x y) ∂ρ ∂ρ := by
  obtain ⟨ι,_,g,hg⟩ := hk
  obtain ⟨κ,_,h,hh⟩ := hl
  let W (a : κ) (p : X × X) : ℝ := h a p.1 * h a p.2 * Real.exp (1 * ∑ i, g i p.1 * g i p.2)
  have hc (a : κ) : Continuous (W a) := by
    unfold W
    fun_prop
  have hi (a : κ) : Integrable (W a) (ρ.prod ρ) :=
    (hc a).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he : (∫ x, ∫ y, l x y * Real.exp (k x y) ∂ρ ∂ρ) = ∑ a, ∫ x, ∫ y, W a (x,y) ∂ρ ∂ρ := by
    calc
      _ = ∫ x, ∫ y, ∑ a, W a (x,y) ∂ρ ∂ρ := by
        simp only [W,hg,hh,Finset.sum_mul,one_mul]
      _ = ∫ p, ∑ a, W a p ∂ρ.prod ρ := (integral_prod _ (integrable_finsetSum _ fun a _ => hi a)).symm
      _ = _ := by
        rw [integral_finsetSum _ fun a _ => hi a]
        exact Finset.sum_congr rfl fun a _ => integral_prod _ (hi a)
  rw [he]
  exact Finset.sum_nonneg fun a _ => ReflectionKernel.integral_nonneg ρ zero_le_one g (h a)

end Split

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Square
end
