module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Scale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A compact signed line is tested using the mass of its initial state.
The estimate of the omitted area holds throughout the same interval. -/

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

structure Line (F : Frame) (G : Rig F.ν) (f g : Point 2 → ℝ) : Prop where
  base : Local G f
  inner : ∀ t, |t| ≤ 1 → Local G (affine f g t)
  active : Segment F f g G.B (G.field * F.mass f)

def ratio (F : Frame) (G : Rig F.ν) (f g : Point 2 → ℝ) (s : ℝ) :=
  F.mass (affine f g (s/2)) / (G.field * F.mass f)

theorem Line.mass (h : Line F G f g) : 0 < F.mass f :=
  zero_lt_one.trans_le (Frame.mass_one h.active.free h.active.smooth
    h.base.source.toCompactSource h.base.source.nonneg)

theorem Line.positive (h : Line F G f g) : 0 < G.field * F.mass f :=
  mul_pos (zero_lt_one.trans_le G.graph.cost) h.mass

theorem Line.upper (h : Line F G f g) {s : ℝ} (hs : |s| ≤ 1/2) :
    |ratio F G f g s| ≤ 1 := by
  have hi : |s/2| ≤ 1 := by rw [abs_div,abs_of_pos (two_pos : (0:ℝ)<2)]; linarith
  have hp := h.active.positive _ hi
  have hm := Frame.mass_one h.active.free h.active.smooth hp.toCompactSource hp.nonneg
  rw [ratio,abs_div,abs_of_pos (zero_lt_one.trans_le hm),abs_of_pos h.positive,div_le_one h.positive]
  exact h.active.mass _ hi

theorem Line.lower (h : Line F G f g) (hk : Tariff G K) : 1 ≤ K*ratio F G f g 0 := by
  rw [ratio,zero_div,affine,zero_smul,add_zero,← mul_div_assoc,one_le_div h.positive]
  exact mul_le_mul_of_nonneg_right hk.field h.mass.le

theorem Line.series (h : Line F G f g) : Series 2 (ratio F G f g) := by
  have hs := (h.active.mass_series G.V.P.wall).narrow
  refine ((hs.scale (G.field * F.mass f)⁻¹).mono ?_).congr fun t _ => ?_
  · rw [abs_of_pos (inv_pos.mpr h.positive),← two_mul]
    rw [mul_left_comm,inv_mul_cancel₀ h.positive.ne',mul_one]
  rw [ratio,← div_eq_inv_mul]

theorem budget (hk : 1 ≤ K) (hb : b ∈ Ioc (0:ℝ) 1) :
    8*K^2 ≤ 8*K^3*b^(-(4:ℝ)) ∧ 3*K^3 ≤ 8*K^3 := by
  have hp := zero_le_one.trans hk
  exact ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk (by norm_num : 2 ≤ (3:ℕ)))
    (by norm_num : (0:ℝ) ≤ 8)).trans (le_mul_of_one_le_right (by positivity)
      (one_le_rpow_of_pos_of_le_one_of_nonpos hb.1 hb.2 (by norm_num))),
    mul_le_mul_of_nonneg_right (by norm_num) (by positivity)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central
end
