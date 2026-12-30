module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Taylor.Budget
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Pressure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The second moment of a compact window under the normalized lattice
field, uniformly in the length. Both color components are controlled by
the transverse one, since the longitudinal response at zero field is a
derivative of a transverse reading. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile

open Critical NonGaussian MeasureTheory Filter Set Real
open Stress.Fixed.Construction.Response (mesh)
open Collision (Window)
open Sphere
open Sphere.Probe (transverse mean covariance partition field zero_window lattice_ward lattice_response)
open Sphere.Barrier.Taylor (Local Budget)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {f q : RealTest} {t : ℝ}

theorem actual_regular (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (t : ℝ) :
    FirstZero.RegularLaw (actual ν S t) := FirstZero.law_regular hν hS _ _

/-- The longitudinal reading vanishes without a source. -/
theorem mean_zero (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (t : ℝ)
    (hf : Window f) : mean (actual ν S t) 0 f = 0 := by
  rw [actual,lattice_ward hν hS _ _ zero_window hf,Probe.transverse_zero,
    show componentTest 1 (0 : RealTest) = 0 from map_zero _]
  simp

theorem partition_ge (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (t : ℝ)
    (hq : Window q) : 1 ≤ partition (actual ν S t) q := by
  have hr := actual_regular hν hS t
  have hz : ∫ ω, field q ω ∂(actual ν S t).toMeasure = 0 := by
    have h := mean_zero hν hS t hq
    rwa [mean,Probe.partition_zero,div_one,show (fun ω => field q ω * exp (field 0 ω)) = field q by
      funext ω; rw [Probe.field_zero,exp_zero,mul_one]] at h
  have hi : Integrable (field q) (actual ν S t).toMeasure := by
    have h := Stress.Shear.Net.Law.integrable_power hr.products (componentTest 0 q) 1
    simp only [pow_one] at h
    exact h
  have he := (Probe.field_gaussian hr hq (le_max_left 0 _) (le_max_right 0 _) 1).1
  simp only [one_mul] at he
  calc
    (1:ℝ) = ∫ ω, (1 + field q ω) ∂(actual ν S t).toMeasure := by
      rw [integral_add (integrable_const 1) hi,hz]
      simp
    _ ≤ _ := integral_mono ((integrable_const 1).add hi) he fun ω => by
      simpa only [add_comm] using add_one_le_exp (field q ω)

private theorem longitudinal (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (t : ℝ)
    (hf : Window f) : ∫ ω, field f ω * field f ω ∂(actual ν S t).toMeasure ≤
      transverse (actual ν S t) 0 f f := by
  have hr := actual_regular hν hS t
  have hd := Probe.mean_deriv (g := f) hr zero_window hf hf 0
  have hc : covariance (actual ν S t) (0+(0:ℝ) • f) f f =
      ∫ ω, field f ω * field f ω ∂(actual ν S t).toMeasure := by
    rw [zero_smul,add_zero,covariance,mean_zero hν hS t hf,Probe.partition_zero,mul_zero,sub_zero,div_one]
    simp only [Probe.field_zero,exp_zero,mul_one]
  rw [hc,hasDerivAt_iff_tendsto_slope_zero] at hd
  refine le_of_tendsto (hd.mono_left (nhdsWithin_mono 0 fun x hx => ne_of_gt hx) :
    Tendsto _ (𝓝[>] (0:ℝ)) _) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0 < s := hs
  have hw : Window (s • f) := ⟨hf.1.smul_left,fun x => mul_nonneg hs'.le (hf.2 x)⟩
  have he : transverse (actual ν S t) (s • f) f (s • f) =
      s * transverse (actual ν S t) (s • f) f f := by
    simp only [transverse,componentTest,map_smul,smul_eq_mul]
    rw [← mul_div_assoc,← integral_const_mul]
    congr 2
    funext ω
    ring
  have hle := (lattice_response hν hS (fieldUnit ν t) (mesh (width t)) zero_window hw hf).2.2
  have h0 : transverse (actual ν S t) 0 f (s • f) = s * transverse (actual ν S t) 0 f f := by
    simp only [transverse,componentTest,map_smul,smul_eq_mul]
    rw [← mul_div_assoc,← integral_const_mul]
    congr 2
    funext ω
    ring
  rw [zero_add] at hle
  change transverse (actual ν S t) (s • f) f (s • f) ≤ transverse (actual ν S t) 0 f (s • f) at hle
  rw [zero_add,zero_add,zero_smul,add_zero,mean_zero hν hS t hf,sub_zero,smul_eq_mul,
    inv_mul_le_iff₀ hs',← h0]
  refine Eq.trans_le ?_ hle
  exact lattice_ward hν hS (fieldUnit ν t) (mesh (width t)) hw hf

theorem moment_le (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (t : ℝ)
    (hf : Window f) : (Collision.moment (actual ν S t) [f] [f]).re ≤
      2 * transverse (actual ν S t) 0 f f := by
  have hr := actual_regular hν hS t
  have hp (i : Fin 2) : Integrable (fun ω : Field 2 =>
      ω (componentTest i f) * ω (componentTest i f)) (actual ν S t).toMeasure := by
    simpa only [sq] using Stress.Shear.Net.Law.integrable_power hr.products (componentTest i f) 2
  have hi : Integrable (fun ω => magnetic ω f * starRingEnd ℂ (magnetic ω f))
      (actual ν S t).toMeasure := by
    simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using
      Collision.integrable_word hr.products [f] [f]
  have hparts (ω : Field 2) : (magnetic ω f * starRingEnd ℂ (magnetic ω f)).re =
      ω (componentTest 0 f) * ω (componentTest 0 f) +
        ω (componentTest 1 f) * ω (componentTest 1 f) := by
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_apply]
    simp [magnetic,Complex.mul_re,Complex.mul_im]
  rw [Collision.moment_singleton]
  refine (integral_re hi).symm.trans_le ?_
  change (∫ ω, (magnetic ω f * starRingEnd ℂ (magnetic ω f)).re ∂(actual ν S t).toMeasure) ≤ _
  simp only [hparts]
  rw [two_mul]
  refine (integral_add (hp 0) (hp 1)).trans_le (add_le_add (longitudinal hν hS t hf) ?_)
  exact (Probe.transverse_zero _ f f).ge

/-- The cost of a compact window is uniform over all lattice lengths. -/
theorem budget (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (t : ℝ) {R : ℝ}, 1 ≤ R → Budget (actual ν S t) R L := by
  obtain ⟨C,hC,h⟩ := tail_energy hν hS
  let D := 2*(C*32^2*9^5)
  have hD : 0 < D := by positivity
  refine ⟨1+√D,le_add_of_nonneg_right (sqrt_nonneg _),fun t R hR f A hA hf hw => ⟨hw,?_⟩⟩
  have hR' := zero_lt_one.trans_le hR
  let l := ⌈8*R⌉₊
  have hl : 0 < l := Nat.ceil_pos.mpr (by positivity)
  have hl' : (0:ℝ) < l := Nat.cast_pos.mpr hl
  have hl₁ : 8*R ≤ l := Nat.le_ceil _
  have hl₂ : (l:ℝ) ≤ 9*R := ((Nat.ceil_lt_add_one (by positivity)).le).trans (by linarith only [hR])
  have hx (x : QFTInfra.Foundation.Point 2) : f x ≤ 32*A*((1+‖x‖/l)^4)⁻¹ := by
    rcases le_or_gt ‖x‖ (8*R) with hx | hx
    · have hq : ‖x‖/l ≤ 1 := (div_le_one hl').mpr (hx.trans hl₁)
      have hp : (1+‖x‖/l)^4 ≤ 16 := by
        calc
          _ ≤ (2:ℝ)^4 := pow_le_pow_left₀ (by positivity) (by linarith only [hq]) 4
          _ = _ := by norm_num
      have hi : (1/16:ℝ) ≤ ((1+‖x‖/l)^4)⁻¹ := by
        rw [one_div]; exact inv_anti₀ (by positivity) hp
      calc
        _ ≤ 2*A := (le_abs_self _).trans (hf.2 x)
        _ = 32*A*(1/16) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hi (by positivity)
    · rw [hf.1 x (by linarith only [hx])]
      positivity
  refine (moment_le hν hS t hw).trans ?_
  calc
    _ ≤ 2*(C*(32*A)^2*(l:ℝ)^5) := mul_le_mul_of_nonneg_left
      (h t hw (by positivity) hl hx) two_pos.le
    _ ≤ 2*(C*(32*A)^2*(9^5*R^6)) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) two_pos.le
      calc
        _ ≤ (9*R)^5 := pow_le_pow_left₀ hl'.le hl₂ 5
        _ = 9^5*R^5 := mul_pow ..
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by decide)) (by positivity)
    _ = (√D)^2*(R^3*A)^2 := by rw [sq_sqrt hD.le]; dsimp only [D]; ring
    _ ≤ (1+√D)^2*(R^3*A)^2 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sqrt_nonneg _) (le_add_of_nonneg_left zero_le_one) 2) (sq_nonneg _)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile
