module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Field
public import ONModel3D.StatisticalMechanics.Stiffness.Ward.Current
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Envelope
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WardSample
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.ShiftDerivativeLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Sums over bond midpoints of smooth functions. They are absolutely convergent,
bounded by a continuous seminorm uniformly in the scale, and their normalized limit
is the integral. The current field is linear in the test and continuous in the
configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open Filter MeasureTheory QFTInfra.Foundation
open QuantumFieldTheory.SpinField.OrderedPhase
open QuantumFieldTheory.SpinField.Critical (RealTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (shiftProbe shiftProbe_apply)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β : ℝ} {T : SpinSpace N →L[ℝ] SpinSpace N}

/-- The unit spin used to read scalar tests as vector tests. -/
def unit : SpinSpace 1 := EuclideanSpace.single 0 1

theorem norm_unit (f : RealTest) (y : Point 2) : ‖directionTest unit f y‖ = |f y| := by
  have h : ‖unit‖ = 1 := by rw [unit, EuclideanSpace.single, PiLp.norm_single, norm_one]
  rw [directionTest_apply, norm_smul, Real.norm_eq_abs, h, mul_one]

/-- A continuous seminorm which controls all normalized sample sums. -/
def sampleNorm : Seminorm ℝ RealTest :=
  (sampleSeminorm 1).comp (directionTest unit).toLinearMap

theorem continuous_sampleNorm : Continuous sampleNorm :=
  (continuous_sampleSeminorm 1).comp (directionTest unit).continuous

theorem abs_le_sampleNorm (f : RealTest) (y : Point 2) : |f y| ≤ sampleNorm f := by
  rw [← norm_unit]
  exact norm_le_sampleSeminorm (directionTest unit f) y

theorem sum_abs_sample_le {r : Scale} (hr : 1 ≤ r.val) (f : RealTest) (S : Finset Site) :
    ∑ x ∈ S, |f (samplePoint r x)| ≤ sampleConstant * r.val^3 * sampleNorm f := by
  simp only [← norm_unit]
  exact sum_norm_sample_le hr (directionTest unit f) S

theorem summable_abs_sample (r : Scale) (f : RealTest) :
    Summable fun x : Site => |f (samplePoint r x)| := by
  simp only [← norm_unit]
  exact summable_norm_sample r _

/-- Half a bond in physical units. -/
def half (r : Scale) (i : Fin 3) : Point 2 := (2 * r.val)⁻¹ • (Pi.single i 1 : Point 2)

/-- The test whose values at sites are the values of `f` at bond midpoints. -/
def bondTest (r : Scale) (i : Fin 3) (f : RealTest) : RealTest := shiftProbe (-half r i) f

theorem bondTest_sample (r : Scale) (i : Fin 3) (f : RealTest) (x : Site) :
    bondTest r i f (samplePoint r x) = f (bondPoint r i x) := by
  rw [bondTest, shiftProbe_apply, sub_neg_eq_add]
  rfl

theorem summable_abs_bond (r : Scale) (i : Fin 3) (f : RealTest) :
    Summable fun x : Site => |f (bondPoint r i x)| := by
  simp only [← bondTest_sample]
  exact summable_abs_sample r _

theorem abs_current_le (i : Fin 3) (x : Site) (σ : SpinConfiguration N) :
    |current β T i x σ| ≤ |β| * ‖T‖ := by
  rw [current, abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (abs_nonneg _)
  have h (z : Site) : ‖(σ z).val‖ = 1 := norm_eq_of_mem_sphere _
  rw [h, mul_one]
  simpa [h] using T.le_opNorm (σ x).val

theorem summable_bond (r : Scale) (i : Fin 3) (f : RealTest) (σ : SpinConfiguration N) :
    Summable fun x : Site => f (bondPoint r i x) * current β T i x σ :=
  Summable.of_norm_bounded ((summable_abs_bond r i f).mul_right (|β| * ‖T‖)) fun x => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (abs_current_le i x σ) (abs_nonneg _)

/-- The current field as a linear map of the test. -/
def currentLinear (β : ℝ) (T : SpinSpace N →L[ℝ] SpinSpace N) (r : Scale)
    (σ : SpinConfiguration N) : (Fin 3 → RealTest) →ₗ[ℝ] ℝ where
  toFun u := currentField β T r u σ
  map_add' u v := by
    simp only [currentField, ← mul_add, ← Finset.sum_add_distrib]
    refine congrArg (r.val ^ (-(3:ℝ)/2) * ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [← (summable_bond r i (u i) σ).tsum_add (summable_bond r i (v i) σ)]
    exact tsum_congr fun x => add_mul (u i (bondPoint r i x)) (v i (bondPoint r i x)) _
  map_smul' c u := by
    simp only [currentField, RingHom.id_apply, smul_eq_mul]
    rw [mul_left_comm, Finset.mul_sum (a := c)]
    refine congrArg (r.val ^ (-(3:ℝ)/2) * ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [← tsum_mul_left]
    exact tsum_congr fun x => mul_assoc c (u i (bondPoint r i x)) _

theorem currentLinear_apply (r : Scale) (σ : SpinConfiguration N) (u : Fin 3 → RealTest) :
    currentLinear β T r σ u = currentField β T r u σ := rfl

theorem continuous_currentField (r : Scale) (u : Fin 3 → RealTest) :
    Continuous (currentField (N := N) β T r u) := by
  refine continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
  refine continuous_tsum (fun x => continuous_const.mul (Ward.continuous_current i x))
    ((summable_abs_bond r i (u i)).mul_right (|β| * ‖T‖)) fun x σ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (abs_current_le i x σ) (abs_nonneg _)

theorem continuous_spinField (v y : SpinSpace N) (r : Scale) (f : RealTest) :
    Continuous (spinField v y r f) :=
  (continuous_eval_const _).comp (continuous_fluctuation v r)

theorem continuous_jointField (v y : SpinSpace N) (r : Scale) (w : Test) :
    Continuous (jointField β T v y r w) :=
  (continuous_currentField r _).add (continuous_spinField v y r _)

/-- Only finitely many bonds meet the support of a compactly supported test. -/
theorem finite_bond {f : RealTest} (hf : HasCompactSupport (⇑f)) (r : Scale) (i : Fin 3) :
    {x : Site | f (bondPoint r i x) ≠ 0}.Finite := by
  have hc : HasCompactSupport (⇑(bondTest r i f)) :=
    hf.comp_homeomorph (Homeomorph.subRight (-half r i))
  obtain ⟨n, hn⟩ := exists_sample_box r _ hc
  refine (box n).finite_toSet.subset fun x hx => ?_
  by_contra h
  exact hx ((bondTest_sample r i f x).symm.trans (hn x h))

/-- The current field of a compact test is a finite sum over any set of bonds
which contains all bonds of the support. -/
theorem currentField_eq_sum {u : Fin 3 → RealTest} {r : Scale} {P : Finset (Site × Fin 3)}
    (hP : ∀ x i, u i (bondPoint r i x) ≠ 0 → (x,i) ∈ P) (σ : SpinConfiguration N) :
    currentField β T r u σ = ∑ p ∈ P, r.val ^ (-(3:ℝ)/2) * u p.2 (bondPoint r p.2 p.1) *
      current β T p.2 p.1 σ := by
  classical
  have h (i : Fin 3) : ∑' x : Site, u i (bondPoint r i x) * current β T i x σ =
      ∑ x ∈ P.image Prod.fst, u i (bondPoint r i x) * current β T i x σ := by
    refine tsum_eq_sum fun x hx => ?_
    by_contra h
    exact hx (Finset.mem_image_of_mem Prod.fst (hP x i (left_ne_zero_of_mul h)))
  have hs : P ⊆ P.image Prod.fst ×ˢ Finset.univ := fun p hp =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_univ _⟩
  rw [currentField]
  simp only [h, mul_assoc, ← Finset.mul_sum]
  refine congrArg (r.val ^ (-(3:ℝ)/2) * ·) ?_
  rw [Finset.sum_subset hs fun p _ hp => ?_, Finset.sum_product_right]
  by_contra h
  exact hp (hP p.1 p.2 (left_ne_zero_of_mul h))

/-- Midpoint sums of a smooth function converge to its integral. -/
theorem tendsto_bond_sum (i : Fin 3) (f : RealTest) :
    Tendsto (fun r : Scale => ∑' x : Site, (r.val⁻¹)^3 * f (bondPoint r i x)) atTop
      (𝓝 (∫ y, f y)) := by
  refine tendsto_of_seq_tendsto fun R hR => ?_
  have h0 := tendsto_sample_tsum hR f
  have hinv : Tendsto (fun n => (R n).val⁻¹) atTop (𝓝 0) :=
    (tendsto_Ioi_atTop.mp hR).inv_tendsto_atTop
  have hh : Tendsto (fun n => half (R n) i) atTop (𝓝 0) := by
    have h := (hinv.const_mul (2:ℝ)⁻¹).smul_const (Pi.single i 1 : Point 2)
    simp only [mul_zero, zero_smul] at h
    exact h.congr fun n => by rw [half, mul_inv]
  have hs : Tendsto (fun n => sampleNorm (bondTest (R n) i f - f)) atTop (𝓝 0) := by
    have hc : Tendsto (fun z : Point 2 => shiftProbe (-z) f) (𝓝 0) (𝓝 f) := by
      have h := (Wick.continuous_real_shift f).tendsto 0
      have he : f.compSubConstCLM ℝ (-(0 : Point 2)) = f := by
        ext y
        simp
      rwa [he] at h
    have h := (continuous_sampleNorm.tendsto 0).comp
      ((tendsto_sub_nhds_zero_iff.mpr hc).comp hh)
    rw [map_zero] at h
    exact h
  have hd : Tendsto (fun n => ∑' x : Site, ((R n).val⁻¹)^3 * f (bondPoint (R n) i x) -
      ∑' x : Site, ((R n).val⁻¹)^3 * f (samplePoint (R n) x)) atTop (𝓝 0) := by
    have hb := hs.const_mul sampleConstant
    rw [mul_zero] at hb
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hR.eventually (eventually_ge_atTop (⟨1, zero_lt_one⟩ : Scale))] with n hn
    have hr : 1 ≤ (R n).val := hn
    have h1 := (summable_abs_bond (R n) i f).of_abs.mul_left (((R n).val⁻¹)^3)
    have h2 := (summable_abs_sample (R n) f).of_abs.mul_left (((R n).val⁻¹)^3)
    rw [← h1.tsum_sub h2]
    simp only [← mul_sub, ← bondTest_sample, ← sub_apply]
    rw [tsum_mul_left, norm_mul]
    have h3 := summable_abs_sample (R n) (bondTest (R n) i f - f)
    have h4 : ‖∑' x, (bondTest (R n) i f - f) (samplePoint (R n) x)‖ ≤
        sampleConstant * (R n).val^3 * sampleNorm (bondTest (R n) i f - f) :=
      (norm_tsum_le_tsum_norm h3).trans (h3.tsum_le_of_sum_le fun S => sum_abs_sample_le hr _ S)
    refine (mul_le_mul_of_nonneg_left h4 (norm_nonneg _)).trans_eq ?_
    have hp := (R n).property.ne'
    rw [Real.norm_of_nonneg (by positivity)]
    field_simp
  have h := hd.add h0
  simp only [sub_add_cancel, zero_add] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
