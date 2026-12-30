module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Heated
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FunProp

/-! A finite family of point fields between heat factors, smeared with test
functions in space and time. The time derivative falls on the test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial

open Filter Set MeasureTheory UniqueCFT.Geometry.Wedge
open scoped Topology ContDiff InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {R : ℝ × ℂ → Motion H} {heat : ℝ → H →L[ℂ] H} {κ : Type*} [Fintype κ]

/-- Smooth functions of compact support in time and space. -/
structure Test where
  toFun : ℝ × ℂ → ℝ
  smooth : ContDiff ℝ ∞ toFun
  compact : HasCompactSupport toFun

/-- The derivative in the negative time direction. -/
def Test.back (h : Test) : Test where
  toFun p := -fderiv ℝ h.toFun p (1,0)
  smooth := ((h.smooth.fderiv_right (by simp)).clm_apply contDiff_const).neg
  compact := (h.compact.fderiv_apply (𝕜 := ℝ) (1,0)).neg

/-- A continuous group of translations in time and space. -/
structure Shift (R : ℝ × ℂ → Motion H) : Prop where
  zero : R 0 = 1
  add : ∀ p q, R (p + q) = R p * R q
  strong : ∀ v, Continuous fun p => R p v

/-- Point fields at the origin between two heat factors. -/
structure Germ (R : ℝ × ℂ → Motion H) (heat : ℝ → H →L[ℂ] H) (κ : Type*) where
  op : κ → ℝ → ℝ → H →L[ℂ] H
  left : ∀ k {a b c}, 0 < a → 0 < b → 0 ≤ c → heat c * op k a b = op k (c + a) b
  right : ∀ k {a b c}, 0 < a → 0 < b → 0 ≤ c → op k a b * heat c = op k a (c + b)
  order : ℕ
  bound : ∀ k, ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ Ioc (0:ℝ) 1, ‖op k a a‖ ≤ C * a^(-(order:ℝ))

theorem Shift.joint (h : Shift R) : Continuous fun p : (ℝ × ℂ) × H => R p.1 p.2 := by
  refine continuous_iff_continuousAt.mpr fun ⟨t,w⟩ => Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ha := Metric.tendsto_nhds.mp ((h.strong w).tendsto t) (ε/2) (half_pos hε)
  filter_upwards [prod_mem_nhds ha (Metric.ball_mem_nhds w (half_pos hε))] with p hp
  calc
    _ ≤ dist (R p.1 p.2) (R p.1 w) + dist (R p.1 w) (R t w) := dist_triangle ..
    _ < ε/2 + ε/2 := add_lt_add (by rw [(R p.1).dist_map]; exact hp.2) hp.1
    _ = ε := add_halves ε

/-- The integrand of a smeared operator. -/
def slice (R : ℝ × ℂ → Motion H) (B : κ → H →L[ℂ] H) (h : κ → Test) (v : H) (p : ℝ × ℂ) : H :=
  ∑ k, (h k).toFun p • R p (B k (R (-p) v))

theorem slice_continuous (hR : Shift R) (B : κ → H →L[ℂ] H) (h : κ → Test) (v : H) :
    Continuous (slice R B h v) :=
  continuous_finsetSum _ fun k _ => (h k).smooth.continuous.smul
    (hR.joint.comp (continuous_id.prodMk ((B k).continuous.comp ((hR.strong v).comp continuous_neg))))

theorem slice_integrable (hR : Shift R) (B : κ → H →L[ℂ] H) (h : κ → Test) (v : H) :
    Integrable (slice R B h v) :=
  integrable_finsetSum _ fun k _ => ((h k).smooth.continuous.smul
    (hR.joint.comp (continuous_id.prodMk ((B k).continuous.comp ((hR.strong v).comp continuous_neg)))))
    |>.integrable_of_hasCompactSupport (h k).compact.smul_right

/-- The mass of a finite family of tests against the norms of the operators. -/
def mass (B : κ → H →L[ℂ] H) (h : κ → Test) : ℝ := ∑ k, ‖B k‖ * ∫ p, |(h k).toFun p|

theorem slice_bound (B : κ → H →L[ℂ] H) (h : κ → Test) (v : H) (p : ℝ × ℂ) :
    ‖slice R B h v p‖ ≤ ∑ k, ‖B k‖ * |(h k).toFun p| * ‖v‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_smul,(R p).norm_map,Real.norm_eq_abs,mul_comm ‖B k‖,mul_assoc]
  exact mul_le_mul_of_nonneg_left (((B k).le_opNorm _).trans_eq (by rw [(R (-p)).norm_map])) (abs_nonneg _)

/-- The field smeared with a finite family of tests. -/
def smeared (hR : Shift R) (B : κ → H →L[ℂ] H) (h : κ → Test) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun v => ∫ p, slice R B h v p
      map_add' := fun v w => by
        rw [← integral_add (slice_integrable hR B h v) (slice_integrable hR B h w)]
        refine integral_congr_ae (.of_forall fun p => ?_)
        simp only [slice,map_add,smul_add,Finset.sum_add_distrib]
      map_smul' := fun c v => by
        rw [RingHom.id_apply,← integral_smul]
        refine integral_congr_ae (.of_forall fun p => ?_)
        simp only [slice,map_smul,Finset.smul_sum]
        exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _ }
    (mass B h) fun v => by
      have hi (k : κ) : Integrable fun p => ‖B k‖ * |(h k).toFun p| * ‖v‖ :=
        (((h k).smooth.continuous.abs.integrable_of_hasCompactSupport (h k).compact.abs).const_mul _).mul_const _
      refine (norm_integral_le_of_norm_le (integrable_finsetSum _ fun k _ => hi k)
        (.of_forall (slice_bound B h v))).trans_eq ?_
      rw [integral_finsetSum _ fun k _ => hi k,mass,Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_mul_const,integral_const_mul]

theorem smeared_apply (hR : Shift R) (B : κ → H →L[ℂ] H) (h : κ → Test) (v : H) :
    smeared hR B h v = ∫ p, slice R B h v p := rfl

theorem smeared_norm (hR : Shift R) (B : κ → H →L[ℂ] H) (h : κ → Test) :
    ‖smeared hR B h‖ ≤ mass B h :=
  LinearMap.mkContinuous_norm_le _ (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _)
    (integral_nonneg fun _ => abs_nonneg _)) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial
