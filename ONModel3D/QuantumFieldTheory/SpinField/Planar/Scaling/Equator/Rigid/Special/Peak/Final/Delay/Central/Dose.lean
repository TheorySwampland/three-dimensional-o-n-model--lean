module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Reader
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose a dose that pays for both the height and the number of occupied
unit boxes. The resulting signed direction remains inside the positive cone. -/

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

def dose (K σ W : ℝ) := 4096*K^2*σ*(4*W)^5

def direction (F : Frame) (K W v σ : ℝ) :=
  (dose K σ W)⁻¹ • (profile F W v σ - cut W)

structure Dose (F : Frame) (G : Rig F.ν) (K W v σ : ℝ) : Prop where
  tariff : Tariff G K
  width : 1 ≤ W
  time : v ∈ Icc (0:ℝ) 1
  small : σ ∈ Ioc (0:ℝ) 1
  size : v ≤ σ*(4*W)^2

namespace Dose

variable (h : Dose F G K W v σ)
include h

theorem pos : 0 < dose K σ W := by
  have hk := h.tariff.pos
  have hw := zero_lt_one.trans_le h.width
  have hs := h.small.1
  unfold dose
  positivity

theorem lower : σ ≤ dose K σ W := by
  have hk := h.tariff.unit
  have hp : 1 ≤ 4096*K^2 := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hk)
  exact (le_mul_of_one_le_left h.small.1.le hp).trans
    (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hp) h.small.1.le)
      (one_le_pow₀ (by linarith only [h.width])))

theorem full : affine (cut W) (direction F K W v σ) (dose K σ W) = profile F W v σ := by
  rw [affine,direction,smul_smul,mul_inv_cancel₀ h.pos.ne',one_smul,add_sub_cancel]

theorem support (y : Point 2) (hy : 4*W ≤ ‖y‖) : direction F K W v σ y = 0 := by
  simp only [direction,Pi.smul_apply,Pi.sub_apply,profile,Pi.mul_apply,
    cut_zero (zero_lt_one.trans_le h.width) hy,zero_mul,sub_zero,smul_zero]

theorem compact : CompactSource (direction F K W v σ) := by
  have ht : CompactSource (cut W) := by
    rw [← flat F]
    exact Central.compact G h.width 0 le_rfl
  exact Variation.compact_scale ((Central.compact G h.width v h.small.1.le).sub ht) _

theorem control (y : Point 2) :
    729*(4*W)^3*|direction F K W v σ y| ≤ cut W y := by
  have hw := zero_lt_one.trans_le h.width
  have hk := h.tariff.pos
  have hs := h.small.1
  rcases le_or_gt (4*W) ‖y‖ with hy|hy
  · rw [h.support y hy,abs_zero,mul_zero]
    exact (cut_mem _ _).1
  have hi := length_bound h.time hs.le y
  have hl : Single.length v σ 0 y - 0 ≤ 2*σ*(4*W)^2 := by
    linarith only [hi.2,h.size,mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hy.le 2) hs.le]
  have he := gain_change G (le_refl (0:ℝ)) hi.1 F.t
  have ha : gain F.ν F.t (exp 0) = 1 := by simp [gain,(amp_pos F.ν F.t).ne']
  rw [ha] at he
  have hu : |boost F v σ y - 1| ≤ K*K*(2*σ*(4*W)^2) :=
    he.trans (mul_le_mul (mul_le_mul h.tariff.slope h.tariff.source G.V.field hk.le)
      hl (by linarith only [hi.1]) (by positivity))
  rw [direction,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,profile,Pi.mul_apply,
    ← mul_sub_one,abs_mul,abs_of_pos (inv_pos.mpr h.pos),abs_mul,abs_of_nonneg (cut_mem _ _).1]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hu (cut_mem _ _).1) (inv_pos.mpr h.pos).le)
      (by positivity : 0 ≤ 729*(4*W)^3)).trans ?_
  unfold dose
  field_simp
  linarith only [(cut_mem W y).1]

theorem bound (y : Point 2) : |direction F K W v σ y| ≤ cut W y :=
  (le_mul_of_one_le_left (abs_nonneg _) (by
    exact one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 729)
      (one_le_pow₀ (by linarith only [h.width] : 1 ≤ 4*W)))).trans (h.control y)

end Dose

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central
end
