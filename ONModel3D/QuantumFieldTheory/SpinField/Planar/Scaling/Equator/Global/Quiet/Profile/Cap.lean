module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Gain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Flat.Mass
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The sensor at the pole of the round source. Its width is of the
order of the smaller of one and the curvature radius, so its support
stays in the unit ball for every curvature. In rescaled coordinates it
is the flat cap at a curvature of at most one quarter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile

open Critical NonGaussian MeasureTheory Filter Set Real
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Collision (Window UnitFn)
open Sphere
open Sphere.Probe.Box (weights)
open Critical (mem_box_norm)
open scoped ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {t s w R L : ℝ} {x : Point 2} {N : ℕ}

/-- Inverse width of the cap. -/
def side (s : ℝ) : ℝ := 2 * √(max 1 s)

/-- Curvature in the coordinates of the cap. -/
def bend (s : ℝ) : ℝ := s / side s^2

theorem side_ge (s : ℝ) : 2 ≤ side s := by
  have h : 1 ≤ √(max 1 s) := one_le_sqrt.mpr (le_max_left ..)
  unfold side
  linarith only [h]

theorem side_pos (s : ℝ) : 0 < side s := two_pos.trans_le (side_ge s)

theorem side_sq (s : ℝ) : side s^2 = 4 * max 1 s := by
  rw [side,mul_pow,sq_sqrt (zero_le_one.trans (le_max_left ..))]
  norm_num

theorem side_small (hs : s ≤ 1) : side s = 2 := by rw [side,max_eq_left hs,sqrt_one,mul_one]

theorem bend_mem (hs : 0 ≤ s) : bend s ∈ Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg hs (sq_nonneg _),(div_le_one (pow_pos (side_pos s) 2)).mpr ?_⟩
  rw [side_sq]
  linarith only [le_max_right 1 s,le_max_left 1 s]

theorem bend_small (hs : s ≤ 1) : bend s = s/4 := by
  rw [bend,side_small hs]
  norm_num

private theorem radius_side (s : ℝ) (x : Point 2) : radius (side s • x)^2 = side s^2 * radius x^2 := by
  rw [Stress.Geometry.radius_smul (side_pos s).le,mul_pow]

theorem chord_bend (s : ℝ) (x : Point 2) : chord (bend s) (side s • x) = chord s x := by
  have h := (pow_pos (side_pos s) 2).ne'
  rw [chord,chord,radius_side,bend,← mul_assoc,div_mul_cancel₀ _ h]

private def capKernel (ν : ProbabilityMeasure (SpinConfiguration 2)) (t s : ℝ) (x : Point 2) : ℝ :=
  gain ν t (chord s x) * flatWeight 3 (bend s) (side s • x)

private theorem capKernel_zero (hs : 0 ≤ s) (hx : 2 < side s * ‖x‖) : capKernel ν t s x = 0 := by
  have h : flatWeight 3 (bend s) (side s • x) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun hm => ?_
    have hb := flatWeight_support 3 (bend_mem hs) hm
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (side_pos s).le] at hb
    exact hb.not_gt hx
  rw [capKernel,h,mul_zero]

private theorem capKernel_compact (ν : ProbabilityMeasure (SpinConfiguration 2)) (t : ℝ)
    (hs : 0 ≤ s) : HasCompactSupport (capKernel ν t s) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Point 2) 1) fun x hx => ?_
  rw [Metric.mem_closedBall,dist_zero_right]
  refine le_of_not_gt fun h => hx (capKernel_zero hs ?_)
  nlinarith only [side_ge s,h]

private theorem capKernel_smooth (hν : IsFreeBoundaryState betaChi ν) (t : ℝ) (hs : 0 ≤ s) :
    ContDiff ℝ ∞ (capKernel ν t s) :=
  (contDiff_iff_contDiffAt.mpr fun x => (gain_smooth hν t (chord_pos hs x)).comp x
    (chord_smooth s).contDiffAt).mul
    ((smooth_flatWeight 3 (bend_mem hs).1).comp (contDiff_const_smul (side s)))

/-- The pole sensor for the source of curvature s. -/
@[no_expose] def cap (hν : IsFreeBoundaryState betaChi ν) (t : ℝ) (hs : 0 ≤ s) : RealTest :=
  (capKernel_compact ν t hs).toSchwartzMap (capKernel_smooth hν t hs)

variable (hν : IsFreeBoundaryState betaChi ν) (hs : 0 ≤ s)

theorem cap_apply (t : ℝ) (x : Point 2) :
    cap hν t hs x = gain ν t (chord s x) * flatWeight 3 (bend s) (side s • x) := by
  unfold cap capKernel
  rfl

theorem cap_window (t : ℝ) : Window (cap hν t hs) :=
  ⟨capKernel_compact ν t hs,fun x =>
    mul_nonneg (gain_pos (chord_pos hs x)).le (flatWeight_nonneg 3 (bend_mem hs).1 _)⟩

theorem cap_zero (t : ℝ) (hx : 2 < side s * ‖x‖) : cap hν t hs x = 0 := by
  rw [cap_apply]
  exact capKernel_zero (ν := ν) (t := t) hs hx

theorem cap_far (t : ℝ) (x : Point 2) (hx : 1 < ‖x‖) : cap hν t hs x = 0 :=
  cap_zero hν hs t (by nlinarith only [side_ge s,hx])

theorem cap_le (t : ℝ) (x : Point 2) : cap hν t hs x ≤ gain ν t (chord s x) := by
  rw [cap_apply]
  refine mul_le_of_le_one_right (gain_pos (chord_pos hs x)).le ?_
  rw [flatWeight,sub_self,neg_zero,rpow_zero,one_mul]
  exact smoothTransition.le_one _

/-- The lattice mass of the cap is of the order of its volume. -/
theorem cap_mass : ∃ C : ℝ, 0 < C ∧ ∀ (z : UnitFn) (t : ℝ) {s : ℝ} (hs : 0 ≤ s) {N : ℕ},
    side s ≤ 2*N → Mass z N (cap hν t hs) (C * (z (mesh N)).val / side s^3) := by
  obtain ⟨C,hC,hg⟩ := gain_bounds hν
  have hC' := zero_lt_one.trans_le hC
  refine ⟨216*C,by positivity,fun z t s hs N hN Ω => ?_⟩
  have hsd := side_pos s
  have hNp : (0:ℝ) < N := by linarith only [hN,side_ge s]
  have hNn : 0 < N := Nat.cast_pos.mp hNp
  let r := ⌊2*(N:ℝ)/side s⌋₊
  have hr₁ : 1 ≤ r := Nat.one_le_floor_iff _ |>.mpr ((one_le_div hsd).mpr hN)
  have hr : (r:ℝ) ≤ 2*N/side s := Nat.floor_le (by positivity)
  have hz := (z (mesh N)).property
  have hn (x : Site) : ‖OrderedPhase.samplePoint (inverseMesh (mesh N)) x‖ = ‖x‖/N := by
    rw [samplePoint_inverseMesh]
    refine (norm_sample_site (mesh N) x).trans ?_
    rw [mesh_val hNn,div_eq_inv_mul]
  have hw (i : ↥Ω) : weights z (mesh N) Ω (cap hν t hs) i ≤
      if i.val ∈ box r then ((N:ℝ)^3)⁻¹ * (z (mesh N)).val * C else 0 := by
    rw [weights,mesh_val hNn,inv_pow]
    split
    · refine mul_le_mul_of_nonneg_left ((cap_le hν hs t _).trans ((hg t _ (chord_ge hs _)).2.trans
        (mul_le_of_le_one_right hC'.le (inv_le_one_of_one_le₀ (one_le_pow₀ (chord_ge hs _))))))
        (mul_nonneg (by positivity) hz.le)
    · next hi =>
      rw [cap_zero hν hs t,mul_zero]
      rw [hn,← mul_div_assoc,lt_div_iff₀ hNp]
      have hm : 2*(N:ℝ)/side s < ‖i.val‖ := by
        by_contra hc
        refine hi (mem_box_norm.mpr ?_)
        refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg r)).mpr fun k => ?_
        have hk := (norm_le_pi_norm i.val k).trans (not_lt.mp hc)
        rw [Int.norm_eq_abs,← Int.cast_abs,← Nat.cast_natAbs] at hk ⊢
        exact Nat.cast_le.mpr (Nat.le_floor hk)
      rw [div_lt_iff₀ hsd] at hm
      linarith only [hm]
  refine (Finset.sum_le_sum fun i _ => hw i).trans ?_
  rw [Finset.sum_coe_sort Ω (fun i => if i ∈ box r then ((N:ℝ)^3)⁻¹ * (z (mesh N)).val * C else 0),
    ← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have hc : ((Ω.filter (· ∈ box r)).card : ℝ) ≤ 27*(2*N/side s)^3 := by
    have h₁ : ((Ω.filter (· ∈ box r)).card : ℝ) ≤ (box r).card :=
      Nat.cast_le.mpr (Finset.card_le_card fun x hx => (Finset.mem_filter.mp hx).2)
    have h₂ : (1:ℝ) ≤ r := by exact_mod_cast hr₁
    refine h₁.trans ?_
    rw [StatisticalMechanics.PhaseDiagram.Pressure.box_card]
    push_cast
    calc
      (2*(r:ℝ)+1)^3 ≤ (3*(2*N/side s))^3 :=
        pow_le_pow_left₀ (by positivity) (by linarith only [h₂,hr]) 3
      _ = _ := by rw [mul_pow]; norm_num
  calc
    _ ≤ 27*(2*N/side s)^3 * (((N:ℝ)^3)⁻¹ * (z (mesh N)).val * C) :=
      mul_le_mul_of_nonneg_right hc (mul_nonneg (mul_nonneg (by positivity) hz.le) hC'.le)
    _ = _ := by field_simp; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile
end
