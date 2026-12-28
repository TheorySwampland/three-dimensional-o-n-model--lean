module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Continue
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound.Unique
public import UniqueCFT.Field.AnalyticGeometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A reading above a plane determines the reading of all exterior words

The configurations of distinct points outside the closed unit ball form
a connected set, and the products of the exterior vectors are analytic
in both configurations.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify

open Critical NonGaussian Scaling MeasureTheory QFTInfra.Foundation QFTInfra.CFT Filter
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open Stress (magneticExtension_conformal)
open Stress.Geometry
open Stress.Shear.Positive (Magnetic outside outside_eq outside_pair)
open Stress.Insertion.Radial (external inv_radius)
open scoped Topology RealInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {n : ℕ}

/-- Distinct points outside the closed unit ball. -/
def Outer (n : ℕ) : Set (Config 2 n) := {y | Function.Injective y ∧ ∀ k, 1 < radius (y k)}

theorem outer_open (n : ℕ) : IsOpen (Outer n) := by
  have h : IsOpen {y : Config 2 n | ∀ k, 1 < radius (y k)} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun k =>
      isOpen_lt continuous_const (continuous_radius.comp (continuous_apply k))
  exact (Stress.Fixed.Construction.isOpen_injective_config n).inter h

theorem outer_preconnected (n : ℕ) : IsPreconnected (Outer n) := by
  let q : Config 2 (n + 1) → Config 2 n := fun x k =>
    (1 + (radius (x k.succ - x 0))⁻¹) • (x k.succ - x 0)
  have hr {x : Point 2} (hx : x ≠ 0) : radius ((1 + (radius x)⁻¹) • x) = radius x + 1 := by
    have h := radius_pos hx
    rw [radius_smul (by positivity), add_mul, one_mul, inv_mul_cancel₀ h.ne']
  have he : Outer n = q '' {x | Function.Injective x} := by
    ext y
    constructor
    · rintro ⟨hy, ho⟩
      have hy₀ (k) : y k ≠ 0 := fun h => by
        have := ho k
        rw [h] at this
        norm_num [radius] at this
      let d (k) := (1 - (radius (y k))⁻¹) • y k
      have hp (k) : 0 < 1 - (radius (y k))⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (ho k))
      have hd (k) : radius (d k) = radius (y k) - 1 := by
        rw [radius_smul (hp k).le, sub_mul, one_mul, inv_mul_cancel₀ (radius_pos (hy₀ k)).ne']
      have hd₀ (k) : d k ≠ 0 := smul_ne_zero (hp k).ne' (hy₀ k)
      have hq (k) : (1 + (radius (d k))⁻¹) • d k = y k := by
        have h₁ : radius (y k) - 1 ≠ 0 := (sub_pos.mpr (ho k)).ne'
        have h₂ := (radius_pos (hy₀ k)).ne'
        rw [hd, smul_smul]
        have h₃ : (1 + (radius (y k) - 1)⁻¹) * (1 - (radius (y k))⁻¹) = 1 := by
          field_simp
          ring
        rw [h₃, one_smul]
      refine ⟨Fin.cons 0 d, Fin.cons_injective_iff.mpr ⟨fun ⟨k, hk⟩ => hd₀ k hk, fun j k hjk => ?_⟩, ?_⟩
      · apply hy
        rw [← hq j, ← hq k, hjk]
      · funext k
        simp only [q, Fin.cons_succ, Fin.cons_zero, sub_zero]
        exact hq k
    · rintro ⟨x, hx, rfl⟩
      have hx₀ (k : Fin n) : x k.succ - x 0 ≠ 0 :=
        sub_ne_zero.mpr fun h => Fin.succ_ne_zero k (hx h)
      refine ⟨fun j k hjk => ?_, fun k => ?_⟩
      · have h₁ := congrArg radius hjk
        simp only [q, hr (hx₀ _)] at h₁
        have h₂ : radius (x j.succ - x 0) = radius (x k.succ - x 0) := add_right_cancel h₁
        simp only [q, h₂] at hjk
        have h₃ := radius_pos (hx₀ k)
        have h₄ := smul_right_injective (Point 2) (show 1 + (radius (x k.succ - x 0))⁻¹ ≠ 0 by positivity) hjk
        exact Fin.succ_injective _ (hx (sub_left_injective h₄))
      · change 1 < radius ((1 + (radius (x k.succ - x 0))⁻¹) • (x k.succ - x 0))
        rw [hr (hx₀ k)]
        linarith [radius_pos (hx₀ k)]
  rw [he]
  refine (UniqueCFT.isPreconnected_distinct_config (n + 1)).image q ?_
  refine continuousOn_pi.mpr fun k => ?_
  have hc : Continuous fun x : Config 2 (n + 1) => x k.succ - x 0 := by fun_prop
  refine ContinuousOn.smul (continuousOn_const.add ((continuous_radius.comp hc).continuousOn.inv₀
    fun x hx => ?_)) hc.continuousOn
  exact (radius_pos (sub_ne_zero.mpr fun h => Fin.succ_ne_zero k (hx h))).ne'

theorem square_analytic (x : Point 2) : AnalyticAt ℝ (fun y : Point 2 => radius y ^ 2) x := by
  have he : (fun y : Point 2 => radius y ^ 2) = fun y => ∑ j, y j ^ 2 :=
    funext fun y => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [he]
  exact Finset.analyticAt_fun_sum _ fun j _ =>
    ((ContinuousLinearMap.proj j : Point 2 →L[ℝ] ℝ).analyticAt x).pow 2

theorem inversion_analytic {x : Point 2} (hx : x ≠ 0) : AnalyticAt ℝ inversion x := by
  have he : inversion = fun y : Point 2 => (radius y ^ 2)⁻¹ • y := rfl
  rw [he]
  exact ((square_analytic x).inv (pow_pos (radius_pos hx) 2).ne').smul analyticAt_id

theorem power_analytic {x : Point 2} (hx : x ≠ 0) (p : ℝ) :
    AnalyticAt ℝ (fun y => radius (inversion y) ^ (2 * p)) x := by
  have hp : 0 < radius x ^ 2 := pow_pos (radius_pos hx) 2
  have hl : AnalyticAt ℝ (fun y : Point 2 => Real.log (radius y ^ 2)) x :=
    (analyticAt_log hp).comp (f := fun y : Point 2 => radius y ^ 2) (square_analytic x)
  have ha := (hl.mul (analyticAt_const (v := -p))).rexp
  refine ha.congr ?_
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  have hy' := radius_pos hy
  change Real.exp (Real.log (radius y ^ 2) * -p) = _
  rw [inv_radius hy, Real.inv_rpow hy'.le, ← Real.rpow_neg hy'.le, Real.rpow_def_of_pos hy',
    Real.log_pow]
  congr 1
  push_cast
  ring

/-- The product of two exterior vectors is analytic in both words. -/
theorem outside_analytic (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (l : Fin n → Fin 2) {p : Config 2 n}
    (hp : p ∈ Outer n) : AnalyticAt ℝ (fun y : Config 2 n × Config 2 n =>
      ⟪outside K Δ l y.1, outside K Δ l y.2⟫) (p, p) := by
  have hc := magneticExtension_conformal hν hS h
  have hp₀ (k) : p k ≠ 0 := fun h => by
    have := hp.2 k
    rw [h] at this
    norm_num [radius] at this
  have hfst (k : Fin n) : AnalyticAt ℝ (fun y : Config 2 n × Config 2 n => y.1 k) (p, p) :=
    ((ContinuousLinearMap.proj k : Config 2 n →L[ℝ] Point 2).comp
      (ContinuousLinearMap.fst ℝ _ _)).analyticAt (p, p)
  have hsnd (k : Fin n) : AnalyticAt ℝ (fun y : Config 2 n × Config 2 n => y.2 k) (p, p) :=
    ((ContinuousLinearMap.proj k : Config 2 n →L[ℝ] Point 2).comp
      (ContinuousLinearMap.snd ℝ _ _)).analyticAt (p, p)
  have hw : AnalyticAt ℝ (fun y : Config 2 n × Config 2 n =>
      ∏ k, radius (inversion (y.1 k)) ^ (2 * Δ)) (p, p) :=
    Finset.analyticAt_fun_prod _ fun k _ =>
      (power_analytic (hp₀ k) Δ).comp (f := fun y : Config 2 n × Config 2 n => y.1 k)
        (x := (p, p)) (hfst k)
  have ha : AnalyticAt ℝ (fun y : Config 2 n × Config 2 n =>
      (Fin.append (inversion ∘ y.1) y.2 : Config 2 (n + n))) (p, p) := by
    refine AnalyticAt.pi (Fin.addCases (fun k => ?_) (fun k => ?_))
    · simp only [Fin.append_left]
      exact (inversion_analytic (hp₀ k)).comp (f := fun y : Config 2 n × Config 2 n => y.1 k)
        (x := (p, p)) (hfst k)
    · simp only [Fin.append_right]
      exact hsnd k
  have hi : Function.Injective (Fin.append (inversion ∘ p) p : Config 2 (n + n)) := by
    refine Fin.append_injective_iff.mpr ⟨(external l hp.1 hp.2).distinct, hp.1, fun j k he => ?_⟩
    have h₁ := (external l hp.1 hp.2).inside j
    have h₂ := hp.2 k
    rw [← he] at h₂
    exact absurd h₁ h₂.not_gt
  have hK := (h.analytic (n + n) (Fin.append l l) _ hi).comp
    (f := fun y : Config 2 n × Config 2 n => (Fin.append (inversion ∘ y.1) y.2 : Config 2 (n + n)))
    (x := (p, p)) ha
  refine (hw.mul hK).congr ?_
  filter_upwards [((outer_open n).prod (outer_open n)).mem_nhds
    (show (p, p) ∈ Outer n ×ˢ Outer n from ⟨hp, hp⟩)] with y hy
  rw [outside_eq K Δ l hy.1.1 hy.1.2, real_inner_smul_left, outside_pair hc l hy.2.1 hy.2.2]
  rfl

/-- The points lie above the plane through the origin. -/
def Upward (y : Config 2 n) : Prop := ∀ k, 0 < y k 0

theorem upward_open (n : ℕ) : IsOpen {y : Config 2 n | Upward y} := by
  simp only [Upward, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun k =>
    isOpen_lt continuous_const ((continuous_apply 0).comp (continuous_apply k))

theorem exists_upward (n : ℕ) : ∃ y : Config 2 n, y ∈ Outer n ∧ Upward y := by
  let y : Config 2 n := fun k => Pi.single 0 ((k : ℝ) + 2)
  have h₀ (k) : y k 0 = (k : ℝ) + 2 := Pi.single_eq_same _ _
  refine ⟨y, ⟨fun j k hjk => ?_, fun k => ?_⟩, fun k => by rw [h₀]; positivity⟩
  · have h := congrFun hjk 0
    rw [h₀, h₀] at h
    exact Fin.ext (by exact_mod_cast add_right_cancel h)
  · have h₁ : |y k 0| ≤ radius (y k) := 
      (norm_le_pi_norm (y k) 0).trans (Scaling.Collision.norm_le_radius _)
    rw [h₀, abs_of_nonneg (by positivity)] at h₁
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    linarith

/-- An analytic function read by a vector above a plane is read by it everywhere. -/
theorem read_all (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (l : Fin n → Fin 2) {F : Config 2 n → ℝ}
    (hF : ∀ y ∈ Outer n, AnalyticAt ℝ F y) (v : Magnetic K Δ)
    (hv : ∀ y ∈ Outer n, Upward y → ⟪v, outside K Δ l y⟫ = F y) :
    ∀ y ∈ Outer n, ⟪v, outside K Δ l y⟫ = F y := by
  obtain ⟨p, hp, hp'⟩ := exists_upward n
  refine reading_on (outer_preconnected n) (outside K Δ l) v
    (fun q hq => outside_analytic hν hS h l hq) hF ⟨p, hp, ?_⟩
  filter_upwards [(outer_open n).mem_nhds hp, (upward_open n).mem_nhds hp'] with y h₁ h₂
  exact hv y h₁ h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify
end
