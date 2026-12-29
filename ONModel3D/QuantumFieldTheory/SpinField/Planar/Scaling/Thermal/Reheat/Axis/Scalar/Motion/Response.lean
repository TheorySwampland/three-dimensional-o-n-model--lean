module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Motion.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Motion.Product
import UniqueCFT.Conformal.DistributionProduct
import Mathlib.MeasureTheory.Integral.Prod

/-! Work is integrated first over magnetic windows and then over
the physical location of the tensor. The response is a finite sum
of ordinary magnetic moments with one differentiated test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Motion

open Critical Filter MeasureTheory QFTInfra.Foundation
open scoped Topology ContDiff

open UniqueCFT (wardProduct tsupport_wardProduct contDiff_wardProduct
  hasCompactSupport_wardProduct)
open FirstZero.Ball (integrate Separate RealWord)

variable {Q : FieldLaw 2} {F : Entries} {n : ℕ} {v : Velocity}
    {u : Config 2 n} {f : Fin n → RealTest}

def mixed (F : Entries) (l : Fin n → Fin 2) (v : Velocity) (f : Fin n → RealTest)
    (x : Point 2) : ℝ :=
  integrate (fun y => density F l v y x) f

theorem interchange (h : Regular F) (l : Fin n → Fin 2) (hv : Solenoidal v)
    (hs : Separate f) (hf : ∀ k, HasCompactSupport ⇑(f k))
    (hu : ∀ k i, ∀ x ∈ tsupport ⇑(f k), v i =ᶠ[𝓝 x] fun _ => u k i) :
    integrate (force F l v) f = ∫ x, mixed F l v f x := by
  let a (y : Config 2 n) (x : Point 2) := density F l v y x * wardProduct f y
  let K := ⋃ i, tsupport (v i)
  have hk : IsCompact K := isCompact_iUnion fun i => hv.compact i
  have hm : Function.support a.uncurry ⊆ tsupport (wardProduct f) ×ˢ K := by
    rintro ⟨y,x⟩ ha
    change density F l v y x * wardProduct f y ≠ 0 at ha
    refine ⟨subset_tsupport _ (right_ne_zero_of_mul ha),?_⟩
    by_contra hx
    refine (left_ne_zero_of_mul ha) (Finset.sum_eq_zero fun i _ =>
      Finset.sum_eq_zero fun j _ => ?_)
    have hvj : x ∉ tsupport (v j) := fun hj => hx (Set.mem_iUnion.mpr ⟨j,hj⟩)
    rw [fderiv_of_notMem_tsupport ℝ hvj,zero_apply,mul_zero]
  have hac : HasCompactSupport a.uncurry :=
    HasCompactSupport.of_support_subset_isCompact ((hasCompactSupport_wardProduct hf).isCompact.prod hk) hm
  have ha : Continuous a.uncurry := by
    apply continuous_of_tsupport
    rintro ⟨y,x⟩ hy
    have hm' := closure_minimal hm ((isClosed_tsupport _).prod hk.isClosed) hy
    have hy' : ∀ i, y i ∈ tsupport ⇑(f i) := tsupport_wardProduct f hm'.1
    have he : y ∈ zone v u := by
      refine ⟨?_,fun k i => hu k i _ (hy' k)⟩
      intro i j hij
      by_contra hne
      exact Set.disjoint_left.mp (hs hne) (hy' i) (hij.symm ▸ hy' j)
    exact (continuous_density h l hv he x).mul
      ((contDiff_wardProduct f).continuous.comp continuous_fst).continuousAt
  unfold integrate force
  simp_rw [← integral_mul_const]
  exact integral_integral_swap_of_hasCompactSupport (f := a) ha hac

def Response (Q : FieldLaw 2) (F : Entries) : Prop :=
  ∀ {n : ℕ} (l : Fin n → Fin 2) (v : Velocity), Solenoidal v →
    ∀ (u : Config 2 n) (f : Fin n → RealTest), Separate f → (∀ k, HasCompactSupport ⇑(f k)) →
      (∀ k i, ∀ x ∈ tsupport ⇑(f k), v i =ᶠ[𝓝 x] fun _ => u k i) →
        (∫ x, mixed F l v f x) = -∑ j, RealWord Q l (slot f u j)

theorem Response.ward {S : LatticeFamily} {η c C : ℝ} (d : Response Q F)
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hQ : Q ∈ family S) (h : Regular F) : Ward Q F := by
  refine Windows.ward ?_ hS hQ h
  intro n l v hv u f hs hf hu
  rw [interchange h l hv hs hf hu,integral_product_derivative hS hg hη hc hC hQ l hf u]
  exact d l v hv u f hs hf hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Motion
end
