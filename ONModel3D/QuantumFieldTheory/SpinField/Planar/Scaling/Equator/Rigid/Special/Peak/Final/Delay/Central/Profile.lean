module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Gain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The physical and the truncated source share the same local shape.
The weight and its Hölder seminorm are controlled at every curvature in the strip. -/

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

theorem compact (G : Rig F.ν) (hW : 1 ≤ W) (v : ℝ) (hs : 0 ≤ σ) :
    CompactSource (profile F W v σ) := by
  have hi : Continuous (fun x => Single.length v σ 0 x) := by
    rw [show (fun x => Single.length v σ 0 x) = Source.Motion.lengthLog v σ 0 0 by
      funext x
      have h₀ : Source.quadratic 0 = 0 := by simp [Source.Motion.quadratic_dot]
      have hu : Source.Motion.U σ 0 0 = 1 := by simp [Source.Motion.U,D,Q,h₀]
      simp only [Single.length,Source.Motion.lengthLog,hu,log_one,add_zero,mul_one,smul_zero,
        exp_neg]]
    exact (Source.Lattice.length_smooth _ hs _ _).continuous
  have hc : Continuous (fun r => gain F.ν F.t (exp r)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (Source.Insertion.gain_hasDerivAt_exp G.V.P.free F.t t).continuousAt
  have hh : HasCompactSupport (profile F W v σ) :=
    (cut_compact (zero_lt_one.trans_le hW)).mul_right
  have hm : Continuous (profile F W v σ) := (cut_smooth W).continuous.mul (hc.comp hi)
  exact ⟨hm.integrable_of_hasCompactSupport hh,hh⟩

theorem profile_at (hW : 1 ≤ W) (hx : ‖x‖ ≤ 1) :
    profile F W v σ x = boost F v σ x := by
  rw [profile,Pi.mul_apply,cut_one (zero_lt_one.trans_le hW) (hx.trans hW),one_mul]

theorem profile_local (G : Rig F.ν) (hW : 1 ≤ W) (hv : v ∈ Icc (0:ℝ) 1)
    (hs : σ ∈ Icc (0:ℝ) 1) : Local G (profile F W v σ) := by
  have hp := zero_le_one.trans G.positive
  have hb := G.V.field
  refine ⟨⟨compact G hW v hs.1,fun y => ?_⟩,fun y hy => ?_⟩
  · rw [profile,Pi.mul_apply,boost]
    have hx := (gain_pos (ν := F.ν) (t := F.t) (exp_pos (Single.length v σ 0 y))).le
    exact ⟨mul_nonneg (cut_mem _ _).1 hx,(mul_le_of_le_one_left hx (cut_mem _ _).2).trans
      (gain_bound G (length_bound hv hs.1 y).1 _)⟩
  rw [profile_at hW hy,profile_at hW (by simp : ‖(0:Point 2)‖ ≤ 1)]
  refine (boost_bound G hv hs.1 y).trans ?_
  rw [G.holder]
  have hi := G.V.exponent.2.trans G.V.T.E.test.small
  have ht : ‖y‖^2 ≤ ‖y‖^G.V.σ := by
    by_cases hz : y = 0
    · simp [hz,Real.zero_rpow G.V.exponent.1.ne']
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr hz) hy (by push_cast; linarith only [hi])
  exact mul_le_mul (by linarith only [mul_nonneg hp hb]) ((mul_le_of_le_one_left
    (sq_nonneg _) hs.2).trans ht) (mul_nonneg hs.1 (sq_nonneg _)) (by positivity)

theorem reduced (hW : 0 < W) (hw : 4*W ≤ w.f) :
    profile F W v σ ≤ Single.field F w v σ 0 ∧
      ∀ y, ‖y‖ ≤ W → Single.field F w v σ 0 y = profile F W v σ y := by
  rw [field_eq]
  have hp : W ≤ w.f := by linarith
  constructor
  · intro y
    rw [profile,profile,Pi.mul_apply,Pi.mul_apply]
    exact mul_le_mul_of_nonneg_right (cut_mono hW hp y) (gain_pos (exp_pos _)).le
  intro y hy
  simp only [profile,Pi.mul_apply,cut_one hW hy,cut_one (hW.trans_le hp) (hy.trans hp)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central
end
