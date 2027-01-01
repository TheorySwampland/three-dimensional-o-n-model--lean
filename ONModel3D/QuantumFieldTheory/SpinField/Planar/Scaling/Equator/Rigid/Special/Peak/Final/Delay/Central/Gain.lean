module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Tariff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On a nonnegative logarithmic displacement the gain and its first derivative
have bounds independent of the lattice time. -/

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

def boost (F : Frame) (v σ : ℝ) (x : Point 2) :=
  gain F.ν F.t (exp (Single.length v σ 0 x))

def profile (F : Frame) (W v σ : ℝ) := cut W * boost F v σ

theorem field_eq (F : Frame) (w : Window) (v σ : ℝ) :
    Single.field F w v σ 0 = profile F w.f v σ := by
  funext x
  simp only [Single.field,Single.window,Frame.source,add_zero,profile,Pi.mul_apply,boost]

theorem flat (F : Frame) (W : ℝ) : profile F W 0 0 = cut W := by
  have hv := (amp_pos F.ν F.t).ne'
  funext x
  simp [profile,boost,Single.length,D,Q,gain,hv]

theorem center (v σ : ℝ) : Single.length v σ 0 0 = v := by
  have hu : Source.quadratic 0 = 0 := by simp [Source.Motion.quadratic_dot]
  simp [Single.length,D,Q,hu]

theorem gain_bound (G : Rig ν) (hy : 0 ≤ y) (t : ℝ) :
    gain ν t (exp y) ≤ G.B := by
  rw [gain,log_exp,← exp_natCast_mul]
  have hh := (G.price.2 t y hy).2
  rw [inv_mul_le_iff₀ (by positivity)]
  refine hh.trans ?_
  rw [mul_comm G.B]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by push_cast; linarith only [hy]))
    G.V.field

theorem gain_change (G : Rig ν) (hy : 0 ≤ y) (hW : y ≤ W) (t : ℝ) :
    |gain ν t (exp W) - gain ν t (exp y)| ≤ G.slope*G.B*(W-y) := by
  have hp := zero_le_one.trans G.positive
  have he (r : ℝ) (hr : r ∈ Icc y W) :
      ‖-codim ν (t+r) * gain ν t (exp r)‖ ≤ G.slope*G.B := by
    rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos (gain_pos (exp_pos r))]
    exact mul_le_mul (G.codim _) (gain_bound G (hy.trans hr.1) t)
      (gain_pos (exp_pos _)).le hp
  have hm := (convex_Icc y W).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (Source.Insertion.gain_hasDerivAt_exp G.V.P.free t r).hasDerivWithinAt)
    he (left_mem_Icc.mpr hW) (right_mem_Icc.mpr hW)
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hW)] using hm

theorem length_le (hv : v ∈ Icc (0:ℝ) 1) (hs : 0 ≤ σ) (x : Point 2) :
    v ≤ Single.length v σ 0 x ∧ Single.length v σ 0 x - v ≤ σ*‖x‖^2 := by
  refine ⟨le_add_of_nonneg_right (log_nonneg (show 1 ≤ D σ _ from
    le_add_of_nonneg_right (Q_nonneg hs _))),?_⟩
  linarith only [(length_bound hv hs x).2]

theorem boost_bound (G : Rig F.ν) (hv : v ∈ Icc (0:ℝ) 1) (hs : 0 ≤ σ)
    (x : Point 2) : |boost F v σ x - boost F v σ 0| ≤ G.slope*G.B*(σ*‖x‖^2) := by
  rw [boost,boost,center]
  have he := length_le hv hs x
  exact (gain_change G hv.1 he.1 F.t).trans
    (mul_le_mul_of_nonneg_left he.2 (mul_nonneg (zero_le_one.trans G.positive) G.V.field))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central
end
