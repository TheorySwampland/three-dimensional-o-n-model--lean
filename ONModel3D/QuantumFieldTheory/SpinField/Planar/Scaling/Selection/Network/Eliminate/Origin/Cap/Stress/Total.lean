module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Window
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The word law at the scaling law, for windows. The strain of a stream
paired with the tensor of a small width and a product of windows equals
minus the sum of the products with one window differentiated, up to a
positive power of the width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Critical.Interaction (Reconstructs Scales)
open QFTInfra.Field.CorrelationFunction
open Stress (position strain)
open Stress.Fixed (Observable)
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Shear.Net.Law
open Stress.Shear.Net.Law.Limit (Motion)
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Response.Probe (profile)
open OrderedPhase.Wick (axisDerivative)
open Equator.Rigid.Special
open Equator.Trace.Source.Local.Report
open Equator.Trace.Source.Local.Report.External.Shell (drift)
open Selection.Observation.Estimate.Discrete (Raw)
open Selection.Observation.Estimate.Discrete.Common.Stokes (Potential velocity probe continuous_probe)
open Selection.Observation.Estimate.Ward.Detector (point)
open QFTInfra.LatticeMaximalCorrelation renaming shift → move
open Law (measured Local)
open scoped Topology

variable {ν : Grid.Law} {S : LatticeFamily} {z : Spacing → Spacing} {m : ℕ}

theorem measured_sum {U : Raw} {L p : ℕ} (hU : Local U L)
    (P : Potential) (R : Finset Site) {I : Type} (s : Finset I) (c : I → ℝ) {Y : I → Observable}
    (hY : ∀ i ∈ s, Continuous (Y i)) :
    measured ν U P p R (fun σ => ∑ i ∈ s, c i * Y i σ) = ∑ i ∈ s, c i * measured ν U P p R (Y i) := by
  simp only [measured,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hX : MemLp (move a (Selection.Observation.Estimate.Ward.Radial.cell U P p a)) 2 ν.toMeasure := by
    have h := ((hU.contract P p a).1.translate a)
    obtain ⟨C,hC⟩ := h.2
    exact MemLp.of_bound h.1.aestronglyMeasurable C (.of_forall hC)
  change (∫ σ, move a _ σ * ∑ i ∈ s, c i * Y i σ ∂ν.toMeasure) = _
  simp only [Finset.mul_sum]
  refine (integral_finsetSum s (f := fun i σ => move a (Selection.Observation.Estimate.Ward.Radial.cell U P p a) σ *
    (c i * Y i σ)) fun i hi => hX.integrable_mul ((memLp_continuous (hY i hi)).const_mul (c i))).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (integral_const_mul (c i) _)
  exact integral_congr_ae (.of_forall fun σ => mul_left_comm _ _ _)

/-- Replace one window by its derivative along the velocity. -/
def derived (F : Fin m → RealTest) (v : Fin m → Point 2) (k : Fin m) : Fin m → RealTest :=
  Function.update F k (∑ d, v k d • axisDerivative d (F k))

/-- The smoothed windows, one of them differentiated. -/
def smoothed (b : Spacing) (h : ℝ) {F : Fin m → RealTest} (hF : ∀ i, HasCompactSupport ⇑(F i))
    (v : Fin m → Point 2) (k : Fin m) : Fin m → RealTest :=
  Function.update (fun i => blur b (F i) (hF i) (profile b h)) k
    (∑ d, v k d • blur b (F k) (hF k) (axisDerivative d (profile b h)))

theorem driven_product (h : ℝ) (b : Spacing) {F : Fin m → RealTest}
    (hF : ∀ i, HasCompactSupport ⇑(F i)) (l : Fin m → Fin 2) (v : Fin m → Point 2) (k : Fin m) :
    driven S z h b hF l v k = product S z b l (smoothed b h hF v k) := by
  funext σ
  rw [product,← Finset.mul_prod_erase _ _ (Finset.mem_univ k),driven,smoothed,Function.update_self]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun i hi => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

theorem motion_sum {I : Type} [Fintype I] {g : I → ℕ → RealTest} {f : I → RealTest}
    (h : ∀ i, Motion (g i) (f i)) (c : I → ℝ) :
    Motion (fun n => ∑ i, c i • g i n) (∑ i, c i • f i) := by
  have hc := fun i => (h i).compact
  have hs := fun i => (h i).support
  have hu := fun i => (h i).uniform
  choose p hp he using hu
  have compact {q : I → RealTest} (hq : ∀ i, HasCompactSupport ⇑(q i)) :
      HasCompactSupport ⇑(∑ i, c i • q i) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_iUnion fun i => (hq i).isCompact) fun y hy => ?_
    by_contra hn
    refine hy ?_
    rw [sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    change c i * q i y = 0
    rw [image_eq_zero_of_notMem_tsupport fun hm => hn (Set.mem_iUnion.mpr ⟨i,hm⟩),mul_zero]
  have hcap : HasCompactSupport ⇑(∑ i, p i) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_iUnion fun i => (hp i).1.isCompact) fun y hy => ?_
    by_contra hn
    refine hy ?_
    rw [sum_apply]
    exact Finset.sum_eq_zero fun i _ => image_eq_zero_of_notMem_tsupport fun hm =>
      hn (Set.mem_iUnion.mpr ⟨i,hm⟩)
  refine ⟨compact hc,fun n => compact fun i => hs i n,∑ i, p i,⟨hcap,fun y => ?_⟩,fun ε hε => ?_⟩
  · rw [sum_apply]
    exact Finset.sum_nonneg fun i _ => (hp i).2 y
  let C := 1 + ∑ i, |c i|
  have hC : 0 < C := by
    have : 0 ≤ ∑ i, |c i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith only [this]
  filter_upwards [eventually_all.mpr fun i => he i (ε/C) (div_pos hε hC)] with n hn y
  rw [sum_apply,sum_apply,sum_apply,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  change |c i * g i n y - c i * f i y| ≤ _
  rw [← mul_sub,abs_mul]
  refine (mul_le_mul_of_nonneg_left (hn i y) (abs_nonneg _)).trans ?_
  have h₁ : |c i| ≤ C := (Finset.single_le_sum (f := fun i => |c i|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ ((hp i).2 y)
  rw [mul_div_assoc',div_le_iff₀ hC,mul_comm]
  exact mul_le_mul_of_nonneg_left h₁ hε.le

theorem smoothed_motion {F : Fin m → RealTest} (hF : ∀ i, HasCompactSupport ⇑(F i))
    (v : Fin m → Point 2) {β : ℕ → Spacing} {η : ℕ → ℝ} (hη : ∀ n, 0 < η n)
    (h₁ : Tendsto η atTop (𝓝 0)) (h₂ : Tendsto (fun n => (β n).val) atTop (𝓝 0))
    (h₃ : Tendsto (fun n => (β n).val / η n) atTop (𝓝 0)) (k i : Fin m) :
    Motion (fun n => smoothed (β n) (η n) hF v k i) (derived F v k i) := by
  by_cases h : i = k
  · subst h
    simp only [smoothed,derived,Function.update_self]
    exact motion_sum (fun d => axis_motion (hF i) hη h₁ h₂ h₃ d) (v i)
  simp only [smoothed,derived,Function.update_of_ne h]
  exact profile_motion (hF i) hη h₁ h₂

theorem weight_bound {β : ℕ → Spacing} (hβ : Vanishing β) {F : Fin m → RealTest}
    (hF : ∀ i, HasCompactSupport ⇑(F i)) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ u in atTop,
      ∑ x ∈ places (β u) hF, |weigh (β u) F x| ≤ C := by
  have h (i : Fin m) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ u in atTop,
      ∑ x ∈ (finite_position_support (β u) (hF i)).toFinset, |(β u).val^3 * F i (position (β u) x)| ≤ C := by
    obtain ⟨D,hD⟩ := (hF i).exists_bound_of_continuous (F i).continuous
    have hl := Stress.Shear.Net.Quadrature.limit hβ (hF i).isCompact (C := D)
      (fun u x => |F i (position (β u) x)|) (fun x => |F i x|)
      (.of_forall fun u x hx => by rw [image_eq_zero_of_notMem_tsupport hx,abs_zero])
      (.of_forall fun u x => by rw [Real.norm_eq_abs,abs_abs]; exact hD _)
      (fun x => (((F i).continuous.abs).tendsto x).comp
        (Stress.Shear.Net.Quadrature.position_tendsto hβ x))
    refine ⟨_ + 1,?_,(hl.eventually_le_const (lt_add_one _)).mono fun u hu => le_trans (le_of_eq ?_) hu⟩
    · have : 0 ≤ ∫ x in tsupport ⇑(F i), |F i x| := integral_nonneg fun _ => abs_nonneg _
      positivity
    rw [tsum_eq_sum (s := (finite_position_support (β u) (hF i)).toFinset) fun x hx => ?_]
    · exact Finset.sum_congr rfl fun x _ => by rw [abs_mul,abs_of_pos (pow_pos (β u).property 3)]
    have : F i (position (β u) x) = 0 := by
      by_contra h
      exact hx ((finite_position_support (β u) (hF i)).mem_toFinset.mpr h)
    rw [this,abs_zero,mul_zero]
  choose C hC hb using h
  refine ⟨∏ i, C i,Finset.prod_pos fun i _ => hC i,?_⟩
  filter_upwards [eventually_all.mpr hb] with u hu
  unfold places weigh
  simp only [Finset.abs_prod]
  rw [← Finset.prod_univ_sum (fun i => (finite_position_support (β u) (hF i)).toFinset)
    (fun i x => |(β u).val^3 * F i (position (β u) x)|)]
  exact Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) fun i _ => hu i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
