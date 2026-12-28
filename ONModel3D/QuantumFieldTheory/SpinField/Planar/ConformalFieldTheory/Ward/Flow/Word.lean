module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward.Diamond
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward.Flow.Parameter
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Differentiate a finite motion of a fixed ordered tensor in the joint
Schwartz topology. No norm bound on the Wightman distribution or on its
order is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward

open Critical Filter QFTInfra.Foundation
open Critical.Rotation (productTest productTest_apply)
open scoped ContDiff Topology

variable {n : ℕ} {w : Test 2 n →L[ℂ] ℂ} {Δ : ℝ} {T : ℝ → RealTest → RealTest}
    {U : Set (Point 2)} {f h : Fin n → RealTest}

/-- A smooth motion of compact test functions with the specified first
variation. Common compact support is needed separately for each input. -/
def FlowAt (Δ : ℝ) (T : ℝ → RealTest → RealTest) (U : Set (Point 2)) : Prop :=
  ∀ f : RealTest, HasCompactSupport ⇑f → tsupport ⇑f ⊆ U →
    T 0 f = f ∧ ContDiff ℝ ∞ (fun p : ℝ × Point 2 => T p.1 f p.2) ∧
    (∃ K : Set (Point 2), IsCompact K ∧ ∀ t, tsupport ⇑(T t f) ⊆ K) ∧
    ∀ x, HasDerivAt (fun t => T t f x) (diamondVariation Δ f x) 0

/-- Invariance for sufficiently small times. The time interval can depend
on the complete list of windows. -/
def PreservesOn (T : ℝ → RealTest → RealTest) (w : Test 2 n →L[ℂ] ℂ)
    (U : Set (Point 2)) : Prop :=
  ∀ f : Fin n → RealTest, (∀ i, HasCompactSupport ⇑(f i)) →
    (∀ i, tsupport ⇑(f i) ⊆ U) → ∀ᶠ t in 𝓝 (0 : ℝ),
      w (productTest (T t ∘ f)) = w (productTest f)

private theorem product_derivative (h₀ : ∀ i, T 0 (f i) = f i)
    (hd : ∀ i x, HasDerivAt (fun t => T t (f i) x) (h i x) 0) (x : Config 2 n) :
    HasDerivAt (fun t => productTest (T t ∘ f) x)
      ((∑ i, productTest (Function.update f i (h i))) x) 0 := by
  have hp := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := fun i t => T t (f i) (x i)) (f' := fun i => h i (x i)) fun i _ => hd i (x i)
  have he := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hp
  simp only [productTest_apply, Function.comp_apply, sum_apply]
  apply he.congr_deriv
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_sum, h₀, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.prod_erase_mul Finset.univ
    (fun j => Function.update f i (h i) j (x j)) (Finset.mem_univ i), Function.update_self]
  congr 2
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

/-- The derivative of a mixed real-time reading is the sum of the
readings with one insertion varied, with no reordering of slots. -/
theorem FlowAt.derivative (ht : FlowAt Δ T U) (w : Test 2 n →L[ℂ] ℂ)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hU : ∀ i, tsupport ⇑(f i) ⊆ U)
    (hh : ∀ i x, h i x = diamondVariation Δ (f i) x) :
    HasDerivAt (fun t => w (productTest (T t ∘ f)))
      (∑ i, w (productTest (Function.update f i (h i)))) 0 := by
  have ha (i) := ht (f i) (hf i) (hU i)
  let u := fun t => productTest (T t ∘ f)
  have hu : ContDiff ℝ ∞ (fun p : ℝ × Config 2 n => u p.1 p.2) := by
    simp only [u, productTest_apply, Function.comp_apply]
    have hv : ContDiff ℝ ∞ (fun p : ℝ × Config 2 n => ∏ i, T p.1 (f i) (p.2 i)) := by
      refine contDiff_prod fun i _ => ?_
      have hi : ContDiff ℝ ∞ (fun p : ℝ × Config 2 n => (p.1, p.2 i)) := by fun_prop
      exact (ha i).2.1.comp hi
    exact Complex.ofRealCLM.contDiff.comp hv
  choose K hk hs using fun i => (ha i).2.2.1
  have hc := isCompact_univ_pi hk
  have hsub (t) : tsupport ⇑(u t) ⊆ Set.univ.pi K := by
    refine closure_minimal ?_ hc.isClosed
    intro y hy i _
    refine hs i t (subset_tsupport _ ?_)
    intro he
    apply hy
    simp only [u, productTest_apply, Function.comp_apply]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) he, Complex.ofReal_zero]
  have hd (i x) : HasDerivAt (fun t => T t (f i) x) (h i x) 0 := by
    rw [hh]
    exact (ha i).2.2.2 x
  have hq := family_quotient (u := u) hu hc hsub
    (product_derivative (fun i => (ha i).1) hd)
  have hw := ((w.restrictScalars ℝ).continuous.tendsto _).comp hq
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simpa only [Function.comp_def, map_smul, map_sub, map_sum, zero_add] using! hw

theorem FlowAt.unitDiamond (ht : FlowAt Δ T U) (hu : U ∈ 𝓝 0) (hw : PreservesOn T w U) :
    UnitDiamond Δ w := by
  refine ⟨U, hu, ?_⟩
  intro f hf hU h hh
  exact (ht.derivative w hf hU hh).unique
    ((hasDerivAt_const (0 : ℝ) (w (productTest f))).congr_of_eventuallyEq (hw f hf hU))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward
end
