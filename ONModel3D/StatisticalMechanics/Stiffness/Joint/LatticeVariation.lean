module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.LatticeGradient
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.LatticeRiemann
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The derivative of a joint field along a rotation by sampled smooth angles is a sum
of spatial averages of the contact density and of the rotated spin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open Filter MeasureTheory QFTInfra.Foundation
open QuantumFieldTheory.SpinField.OrderedPhase
open QuantumFieldTheory.SpinField.OrderedPhase.Wick (testMul testMul_apply
  hasCompactSupport_testMul_left hasCompactSupport_testMul_right)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open PhaseDiagram.Infrared (flow hasDerivAt_flow)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N}

/-- The contact density on the `i` bond at the origin. -/
def contactAt (β : ℝ) (T : SpinSpace N →L[ℝ] SpinSpace N) (i : Fin 3) :
    C(SpinConfiguration N, ℝ) :=
  ⟨fun σ => β * ⟪T (σ 0).val, T (σ (Pi.single i 1)).val⟫_ℝ, continuous_const.mul
    ((T.continuous.comp (Ward.continuous_site 0)).inner
      (T.continuous.comp (Ward.continuous_site _)))⟩

/-- The component of the rotated spin at the origin. -/
def rotatedAt (T : SpinSpace N →L[ℝ] SpinSpace N) (y : SpinSpace N) :
    C(SpinConfiguration N, ℝ) :=
  ⟨fun σ => ⟪y, T (σ 0).val⟫_ℝ, continuous_const.inner (T.continuous.comp (Ward.continuous_site 0))⟩

/-- The density which multiplies each term of the variation. -/
def density (r : Scale) (g : RealTest) (w : Test) : Test
  | none => testMul g (w none)
  | some i => bondTest r i (testMul (w (some i)) (slope r g i))

/-- The observable which each density averages. -/
def response (β : ℝ) (T : SpinSpace N →L[ℝ] SpinSpace N) (y : SpinSpace N) :
    Option (Fin 3) → C(SpinConfiguration N, ℝ)
  | none => rotatedAt T y
  | some i => contactAt β T i

/-- The derivative of the joint field under the rotation. -/
def drift (β : ℝ) (T : SpinSpace N →L[ℝ] SpinSpace N) (y : SpinSpace N) (r : Scale)
    (g : RealTest) (w : Test) (σ : SpinConfiguration N) : ℝ :=
  ∑ a, average r (density r g w a) (response β T y a) σ

theorem compact_density (r : Scale) (g : RealTest) {w : Test} (hw : Compact w) :
    Compact (density r g w) := by
  intro a
  cases a with
  | none => exact hasCompactSupport_testMul_right g (hw none)
  | some i =>
    exact (hasCompactSupport_testMul_left (hw (some i)) _).comp_homeomorph
      (Homeomorph.subRight (-half r i))

theorem continuous_drift (y : SpinSpace N) (r : Scale) (g : RealTest) {w : Test}
    (hw : Compact w) : Continuous (drift β T y r g w) :=
  continuous_finsetSum _ fun a _ => continuous_average (compact_density r g hw a) r _

/-- Finitely many sites carry all values of a compact test. -/
theorem exists_common_sites {w : Test} (hw : Compact w) (r : Scale) : ∃ S : Finset Site,
    (∀ i x, w (some i) (bondPoint r i x) ≠ 0 → x ∈ S) ∧ ∀ x, w none (samplePoint r x) ≠ 0 → x ∈ S := by
  classical
  obtain ⟨P,hP⟩ := exists_bonds (u := fun i => w (some i)) (fun i => hw _) r
  obtain ⟨S,hS⟩ := exists_sample_sites (hw none) r
  exact ⟨P.image Prod.fst ∪ S, fun i x h => Finset.mem_union_left _
    (Finset.mem_image_of_mem Prod.fst (hP x i h)), fun x h => Finset.mem_union_right _ (hS x h)⟩

theorem spinField_eq_sum (v y : SpinSpace N) {r : Scale} {f : RealTest} {S : Finset Site}
    (hS : ∀ x, f (samplePoint r x) ≠ 0 → x ∈ S) (σ : SpinConfiguration N) :
    spinField v y r f σ =
      ∑ x ∈ S, r.val ^ (-(5:ℝ)/2) * (f (samplePoint r x) * ⟪y, (σ x).val - v⟫_ℝ) := by
  refine ((isFluctuation v r).2 σ (directionTest y f)).unique ?_
  have h (x : Site) : r.val ^ (-(5:ℝ)/2) * ⟪directionTest y f (samplePoint r x), (σ x).val - v⟫_ℝ =
      r.val ^ (-(5:ℝ)/2) * (f (samplePoint r x) * ⟪y, (σ x).val - v⟫_ℝ) := by
    rw [directionTest_apply, real_inner_smul_left]
  refine HasSum.congr_fun (hasSum_sum_of_ne_finset_zero fun x hx => ?_) h
  have h0 : f (samplePoint r x) = 0 := by
    by_contra hn
    exact hx (hS x hn)
  rw [h0, zero_mul, mul_zero]

theorem scale_current (r : Scale) :
    r.val ^ (-(3:ℝ)/2) * r.val ^ (-(1:ℝ)/2) = (r.val⁻¹)^3 * r.val := by
  have hr : (0:ℝ) < r.val := r.property
  rw [← Real.rpow_add hr, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hr.le]
  nth_rewrite 3 [← Real.rpow_one r.val]
  rw [← Real.rpow_add hr]
  norm_num

theorem scale_spin (r : Scale) : r.val ^ (-(5:ℝ)/2) * r.val ^ (-(1:ℝ)/2) = (r.val⁻¹)^3 := by
  have hr : (0:ℝ) < r.val := r.property
  rw [← Real.rpow_add hr, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hr.le]
  norm_num

/-- The derivative of the current field along the rotation. -/
theorem hasDerivAt_currentField (hT : T.adjoint = -T) (y : SpinSpace N) (r : Scale) (g : RealTest)
    (hg : HasCompactSupport (⇑g)) {w : Test} (hw : Compact w) (σ : SpinConfiguration N) (t : ℝ) :
    HasDerivAt (fun s => currentField β T r (fun i => w (some i))
        (flow (Ward.generator T hT) (angle r g hg) s σ))
      (∑ i, average r (density r g w (some i)) (response β T y (some i))
        (flow (Ward.generator T hT) (angle r g hg) t σ)) t := by
  classical
  obtain ⟨S,hS,_⟩ := exists_common_sites hw r
  have hP (x : Site) (i : Fin 3) (h : w (some i) (bondPoint r i x) ≠ 0) :
      (x,i) ∈ S ×ˢ (Finset.univ : Finset (Fin 3)) :=
    Finset.mem_product.mpr ⟨hS i x h, Finset.mem_univ _⟩
  simp only [currentField_eq_sum (u := fun i => w (some i)) hP]
  let ω := flow (Ward.generator T hT) (angle r g hg) t σ
  have hj (x : Site) (i : Fin 3) : HasDerivAt
      (fun s => current β T i x (flow (Ward.generator T hT) (angle r g hg) s σ))
      ((angle r g hg (x + Pi.single i 1) - angle r g hg x) *
        (β * ⟪T (ω x).val, T (ω (x + Pi.single i 1)).val⟫_ℝ)) t := by
    have h1 := hasDerivAt_flow (Ward.generator T hT) (angle r g hg) t σ
    have h2 : HasDerivAt (fun s => T (flow (Ward.generator T hT) (angle r g hg) s σ x).val)
        (angle r g hg x • T (T (ω x).val)) t :=
      (T.hasFDerivAt.comp_hasDerivAt t (h1 x)).congr_deriv (map_smul T _ _)
    refine ((HasDerivAt.inner ℝ h2 (h1 (x + Pi.single i 1))).const_mul β).congr_deriv ?_
    rw [real_inner_smul_right, real_inner_smul_left, Ward.skew_inner hT (T _)]
    change β * (_ * ⟪T (ω x).val, T (ω (x + Pi.single i 1)).val⟫_ℝ + _) = _
    ring
  refine (HasDerivAt.fun_sum fun p _ => (hj p.1 p.2).const_mul
    (r.val ^ (-(3:ℝ)/2) * w (some p.2) (bondPoint r p.2 p.1))).congr_deriv ?_
  rw [Finset.sum_product_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd (x : Site) : density r g w (some i) (samplePoint r x) =
      w (some i) (bondPoint r i x) * slope r g i (bondPoint r i x) := by
    rw [density, bondTest_sample, testMul_apply]
  rw [average_eq_sum (S := S) fun x hx => hS i x (left_ne_zero_of_mul (hd x ▸ hx))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hd, slope_bond, angle_apply, angle_apply]
  change _ = _ * (β * ⟪T (ω (x + 0)).val, T (ω (x + Pi.single i 1)).val⟫_ℝ)
  rw [add_zero]
  linear_combination (w (some i) (bondPoint r i x) *
    (g (samplePoint r (x + Pi.single i 1)) - g (samplePoint r x)) *
      (β * ⟪T (ω x).val, T (ω (x + Pi.single i 1)).val⟫_ℝ)) * scale_current r

/-- The derivative of the spin field along the rotation. -/
theorem hasDerivAt_spinField (hT : T.adjoint = -T) (v y : SpinSpace N) (r : Scale) (g : RealTest)
    (hg : HasCompactSupport (⇑g)) {w : Test} (hw : Compact w) (σ : SpinConfiguration N) (t : ℝ) :
    HasDerivAt (fun s => spinField v y r (w none)
        (flow (Ward.generator T hT) (angle r g hg) s σ))
      (average r (density r g w none) (response β T y none)
        (flow (Ward.generator T hT) (angle r g hg) t σ)) t := by
  obtain ⟨S,_,hS⟩ := exists_common_sites hw r
  simp only [spinField_eq_sum v y hS]
  let ω := flow (Ward.generator T hT) (angle r g hg) t σ
  have h1 (x : Site) : HasDerivAt
      (fun s => ⟪y, (flow (Ward.generator T hT) (angle r g hg) s σ x).val - v⟫_ℝ)
      (angle r g hg x * ⟪y, T (ω x).val⟫_ℝ) t := by
    refine (HasDerivAt.inner ℝ (hasDerivAt_const t y)
      ((hasDerivAt_flow (Ward.generator T hT) (angle r g hg) t σ x).sub_const v)).congr_deriv ?_
    rw [inner_zero_left, add_zero, real_inner_smul_right]
    rfl
  refine (HasDerivAt.fun_sum fun x _ => ((h1 x).const_mul _).const_mul _).congr_deriv ?_
  change _ = average r (testMul g (w none)) (rotatedAt T y) ω
  rw [average_eq_sum (S := S) fun x hx => hS x (right_ne_zero_of_mul
    ((testMul_apply g (w none) _).symm.trans_ne hx))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [testMul_apply, angle_apply]
  change _ = _ * ⟪y, T (ω (x + 0)).val⟫_ℝ
  rw [add_zero]
  linear_combination (w none (samplePoint r x) * g (samplePoint r x) *
    ⟪y, T (ω x).val⟫_ℝ) * scale_spin r

theorem hasDerivAt_jointField (hT : T.adjoint = -T) (v y : SpinSpace N) (r : Scale) (g : RealTest)
    (hg : HasCompactSupport (⇑g)) {w : Test} (hw : Compact w) (σ : SpinConfiguration N) (t : ℝ) :
    HasDerivAt (fun s => jointField β T v y r w
        (flow (Ward.generator T hT) (angle r g hg) s σ))
      (drift β T y r g w (flow (Ward.generator T hT) (angle r g hg) t σ)) t := by
  rw [drift, Fintype.sum_option, add_comm]
  exact (hasDerivAt_currentField hT y r g hg hw σ t).add
    (hasDerivAt_spinField (β := β) hT v y r g hg hw σ t)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
