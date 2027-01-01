module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Site
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Interpolate the quadratic variation at the origin with the global bound on the positive field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut kernel)
open Selection.Speed (spacing)
open QFTInfra.Foundation (Point radius)
open QFTInfra.LatticeMaximalCorrelation (shift shift_smul)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {F G : Frame} {X Y : Observable} {u v t s a b c d L R : ℝ} {w : Window}
    {x y : Point 2} {z : Site} {f g ω ψ : Point 2 → ℝ}

open WallFilter (m Polar Reading)
open Equator.Quiet.Profile.Insertion (Rate Pricing PositiveSource)
variable {M K H J α ε q l b₁ n : ℝ}

open Source (quadratic quadratic_nonneg)
open Source.Motion (D D_pos Q_nonneg)
open Source.Lattice (scalePrice)
open Equator.Quiet.Profile.Insertion (cut_mem cut_one)
variable {ν : Construction.Mesh.Grid.Law} {σ : ℝ}

open Price (Paid)
open Source.Representation
open Source.Expansion (Schedule actual corrected)
open Source.Cloud (Slice)
variable {C B δ γ : ℝ}

open QFTInfra.LatticeMaximalCorrelation (shift_zero)
open Source.Insertion (point_bounded)
open Source.Expansion (counter counter_le)
variable {S : Scheme F.ν}

open Equator.Quiet.Profile.Insertion

theorem modulus_factor (hs : 0 < σ) (hr : 0 ≤ R) (ha : α ∈ Ioc (0:ℝ) (1/8)) :
    min (σ*R^2) 1 ≤ (1+σ)^(1/8:ℝ) * R^α := by
  have hu : 1 ≤ 1+σ := le_add_of_nonneg_right hs.le
  have h₀ := ha.1
  have h₁ := ha.2
  have ht : min (σ*R^2) 1 ≤ ((1+σ)*R^2)^(α/2) := by
    rcases le_total ((1+σ)*R^2) 1 with h|h
    · refine (min_le_left ..).trans ?_
      refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg R)).trans ?_
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge_of_imp
        (show 0 ≤ (1+σ)*R^2 by positivity) h (by linarith only [h₁] : α/2 ≤ 1)
        (fun _ hy => (one_ne_zero hy).elim)
    exact (min_le_right ..).trans (one_le_rpow h (by positivity))
  have hR : (R^2)^(α/2) = R^α := by
    rw [← rpow_natCast,← rpow_mul hr,show ((2:ℕ):ℝ)*(α/2) = α by push_cast; ring]
  rw [mul_rpow (by positivity) (sq_nonneg _),hR] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right
    (rpow_le_rpow_of_exponent_le hu (by linarith only [h₁])) (by positivity))

def modulus (S : Scheme ν) := S.data.H + S.B

theorem modulus_nonneg (S : Scheme ν) : 0 ≤ modulus S :=
  add_nonneg S.data.holder S.data.field

theorem Receiver.regular (h : Receiver F w S a q M l s) (hσ : 0 < σ) (hb : 34*b ≤ 1) :
    Source.Cloud.Regular (Single.field F w 0 σ 0) (F.position 0) S.data.σ
      (modulus S*(1+σ)^(1/8:ℝ)) b := by
  intro y hy
  have hi := Seam.regular S.data.P.free S.gain S.codim hσ h.outer le_rfl hb y hy
  rw [← S.field,Real.rpow_two,mul_assoc] at hi
  have ht := (h.field hσ).range
  have hp := ht y
  have hh := ht (F.position 0)
  have he := S.data.holder
  have hv := modulus_factor (R := dist y (F.position 0)) hσ dist_nonneg
    (α := S.data.σ) ⟨S.data.exponent.1,S.data.exponent.2.trans S.data.T.E.test.small⟩
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (modulus_nonneg _))
  rcases le_total (σ*dist y (F.position 0)^2) 1 with hu|hu
  · rw [min_eq_left hu]
    exact hi.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right S.data.field) (by positivity))
  rw [min_eq_right hu,mul_one,modulus]
  exact abs_le.mpr ⟨by linarith only [hp.1,hh.2,he],by linarith only [hp.2,hh.1,he]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
