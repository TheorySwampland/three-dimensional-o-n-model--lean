module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Kernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Return to the physical distance and collect constants before taking the
late threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame PositiveSource)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Strong (Placement)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {z : Peak.Sample} {r : Rates} {m : ℕ}
    {F : Frame} {w : Window} {B C R A b σ v K M : ℝ} {f : Point 2 → ℝ}

open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Rate Pricing Edge cut cut_zero cut_mem cut_one)
open Equator.Quiet.Profile.Price (Paid)
open Equator.Quiet.Profile.Transport
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Source.Representation
open Source.Expansion (Schedule affine Series actual corrected)
open Source.Insertion (cov)
open Source.Lattice (siteAt)

variable {q t l a d u H L E J N : ℝ} {x : Point 2} {g ω : Point 2 → ℝ}
    {Y Z : Observable} {j : Site}

variable {G : Rig F.ν}
open Equator.Quiet.Profile.Insertion
open Source.Expansion (counter_le counter_nonneg)
open Source.Cloud (cov_smul cov_sub)

open Source.Expansion (Leg Posted measured Segment)
variable {h₀ : ℝ}

open Source.Motion (D Q D_pos Q_nonneg quadratic_norm)
open Equator.Quiet.Profile.Insertion (cut_smooth cut_compact)
variable {W y : ℝ} {p₀ : Point 2}
variable {β : ℝ}

structure Cap (K A R C : ℝ) : Prop where
  large : 2 ≤ C
  threshold : R^512 ≤ C
  zero : K^5*(10^9*K)^4 ≤ C
  difference : kernelCost K A * (10^9*K)^4 ≤ C

theorem cap (K A R : ℝ) : ∃ C, Cap K A R C := by
  have hh : ∀ᶠ C in atTop, Cap K A R C := by
    filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (R^512),
      eventually_ge_atTop (K^5*(10^9*K)^4),eventually_ge_atTop (kernelCost K A*(10^9*K)^4)]
      with C hc hi hj hk
    exact ⟨hc,hi,hj,hk⟩
  exact hh.exists

def Request (F : Frame) (w : Window) (a M E C : ℝ) :=
  (∀ x : Point 2, ‖x‖ ∈ Icc (exp (-(9/10*M))) 1 →
    |Delay.raw F w 0 0 x| ≤ C*a*‖x‖^(-(4:ℝ))) ∧
  ∀ σ ∈ Icc (exp (-E)) 1, ∀ L ∈ Icc 1 (exp (M/4)), σ*L^2 ≤ 1/C →
  ∀ v ∈ Icc 0 (σ*L^2), ∀ x : Point 2, ‖x‖ ∈ Icc (exp (-(9/10*M))) L →
    |Delay.raw F w v σ x - Delay.raw F w 0 0 x| ≤ C*a*σ^(15/16:ℝ)*L^(100:ℝ)*‖x‖^(-(4:ℝ))

theorem Region.estimate (h : Region F w G a q t M E N K R)
    (hm : Modulus (8*N) A) (hA : 1 ≤ A) (hc : Cap K A R C) : Request F w a M E C := by
  have hK := h.tariff.pos
  have ha := h.chain.size
  have hC : 0 < C := by linarith only [hc.large]
  constructor
  · intro x hx
    have hh := h.pair hx.1
    have hr := relative h.tariff ((exp_pos _).trans_le hx.1) le_rfl hx.2
    rw [one_pow,mul_one] at hr
    refine (hh.origin_price h.tariff).trans ((mul_le_mul_of_nonneg_left hr
      (by positivity : 0 ≤ K^5*a)).trans ?_)
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc.zero ha.le) (rpow_nonneg (norm_nonneg x) _))
  intro σ hs L hl hd v hv x hx
  have hp := (exp_pos _).trans_le hs.1
  have hL := zero_lt_one.trans_le hl.1
  have hi := hd.trans (one_div_le_one_div_of_le two_pos hc.large)
  have hr := lt_of_lt_of_le zero_lt_one h.start
  have hy := (le_mul_of_one_le_right hp.le (one_le_pow₀ hl.1 (n := 2))).trans hd
  have hs' := reach_floor hp hr (hy.trans (one_div_le_one_div_of_le
    (pow_pos hr _) hc.threshold))
  have hh := h.trial hx.1 hs hs' hl hx.2
  have hu := hh.kernel ⟨hv.1,by linarith only [hv.2,hi]⟩ hv.2 hi hm hA
  have hz := relative h.tariff ((exp_pos _).trans_le hx.1) hl.1 hx.2
  have hn := kernelCost_nonneg hK.le hA
  unfold decay at hu
  refine hu.trans ((mul_le_mul_of_nonneg_left hz (by positivity)).trans ?_)
  have hi : L^9 ≤ L^(100:ℝ) := by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le hl.1 (by norm_num)
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc.difference ha.le)
      (rpow_nonneg hp.le (15/16))) hi (by positivity) (by positivity))
    (rpow_nonneg (norm_nonneg x) (-(4:ℝ))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central
end
