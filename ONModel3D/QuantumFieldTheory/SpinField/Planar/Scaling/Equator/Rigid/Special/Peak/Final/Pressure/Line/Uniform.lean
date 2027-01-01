module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pressure.Line.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Dyadic approximation of the true normalized reading, uniformly in the opening size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pressure

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov bulk)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (CompactSource PositiveSource Pricing Rate)
open Price (Paid Hole)
open Source.Expansion (Schedule affine Series)
open scoped Classical

variable {F : Frame} {B C D K M H L U X₀ A a u v d q b r l γ t ε : ℝ}
    {f g ω : Point 2 → ℝ} {x y : Point 2} {z : Site} {P : Pricing F.ν B}
    {Y X : Observable} {I : Finset Site}
open Source.Expansion (Segment)
open Single.Pressure (Small Power)
open Source.Expansion (Leg Posted Family raw Taylor)
open Source.Insertion (mean_sub mean_smul mass_pos)
variable {N : ℝ} {W : Family}
open Source.Expansion (actual corrected counter_le half_mem)
open Source.Representation.Wall (span)
open Single (Station reach fixed singleCost)
variable {s : Schedule F.ν B} {n m k : ℕ} {J E : ℝ}

structure Order (s : Schedule ν B) (K C D : ℝ) : Prop where
  scale : 1 ≤ C
  series : 2*(1+K)*s.high ≤ C
  error : (1+K)*fee s ≤ C
  size : singleCost s*(1+K) ≤ C*(reach s.T)^(s.σ/2)
  sum : ∀ {l : ℝ} {f : ℝ → ℝ} {g : ℝ → ℝ → ℝ},
    0 < l → l ≤ reach s.T →
    (∀ r ∈ Icc l (reach s.T), Series (C*r^(-(7:ℝ))) (g r)) →
    Series (C*l^(-(7:ℝ))) f →
    (∀ r ∈ Icc l (reach s.T), ∀ t : ℝ, |t| ≤ 1/2 → |g r t-f t| ≤ C*r^(s.σ/2)) →
    (∀ t : ℝ, |t| ≤ 1/2 → |f t| ≤ C*(reach s.T)^(s.σ/2)) →
    |deriv f 0| ≤ D ∧ ∀ t : ℝ, |t| ≤ 1/2 → |f t - f 0 - deriv f 0*t| ≤ D*t^2

theorem order (s : Schedule ν B) (K : ℝ) : ∃ C D, Order s K C D := by
  have h₁ := Single.reach_pos s.T
  have h₂ : reach s.T ≤ 1 := by linarith only [Single.reach_le s.T,Single.fixed_small s.T]
  obtain ⟨A,_,ha⟩ := Source.Expansion.dyadic (half_pos s.exponent.1) (by norm_num : (0:ℝ) < 7)
  let C := max (max 1 (2*(1+K)*s.high)) (max ((1+K)*fee s)
    (singleCost s*(1+K)/(reach s.T)^(s.σ/2)))
  have hc : 1 ≤ C := (le_max_left ..).trans (le_max_left ..)
  exact ⟨C,A*C*(reach s.T)^(s.σ/2/2),hc,(le_max_right ..).trans (le_max_left ..),
    (le_max_left ..).trans (le_max_right ..),(div_le_iff₀ (rpow_pos_of_pos h₁ _)).mp
      ((le_max_right ..).trans (le_max_right ..)),fun hl hb => ha hl hb h₂ hc⟩

theorem Column.first (h : Column F s a l u K f g ω) (hK : 0 ≤ K) (hc : Order s K C D) :
    First (remainder D (2*(2*(1+K))) (singleCost s)) (path F a u ω f g) := by
  have hl := h.ready.positive
  have hx := single_series h.segment hK h.original
  have ho := hc.sum (g := fun r => numerator F f g (corrected F a (max u r) r 0 ω))
    hl h.lower (fun r hr => (single_series h.segment hK (h.opened _ hr)).mono
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc.series (rpow_pos_of_pos (hl.trans_le hr.1) _).le))
    (hx.mono (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc.series (rpow_pos_of_pos hl _).le))
    (fun r hr t ht => (h.error hr ht).trans (mul_le_mul_of_nonneg_right hc.error
      (rpow_pos_of_pos (hl.trans_le hr.1) _).le))
    (fun t ht => (h.size ht).trans hc.size)
  exact divide (f := numerator F f g (actual F a u 0 ω)) ⟨hx.taylor.1,ho⟩
    (ratio_series h.segment s.P.wall).taylor h.ratio_one
    (fun _ ht => h.bound ht) (fun t _ => h.equation t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pressure
end
