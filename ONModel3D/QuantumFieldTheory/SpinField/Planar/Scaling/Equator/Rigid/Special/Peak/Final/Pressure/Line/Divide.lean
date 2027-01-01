module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pressure.Line.Series
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The normalized mean admits a uniform affine approximation when the denominator starts at one and the ratio is bounded on the segment. -/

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

def First (K : ℝ) (f : ℝ → ℝ) :=
  ∃ b : ℝ, |b| ≤ K ∧ ∀ t : ℝ, |t| ≤ 1/2 → |f t - f 0 - b*t| ≤ K*t^2

theorem First.change {f : ℝ → ℝ} (h : First K f) (ht : |t| ≤ 1/2) :
    |f t-f 0| ≤ 2*K*|t| := by
  obtain ⟨b,hb,he⟩ := h
  have hk := (abs_nonneg _).trans hb
  have hx := abs_add_le (f t-f 0-b*t) (b*t)
  rw [sub_add_cancel,abs_mul] at hx
  have hu := mul_le_of_le_one_left (abs_nonneg t) (by linarith only [ht] : |t| ≤ 1)
  rw [← sq,sq_abs] at hu
  linarith only [hx,he t ht,mul_le_mul_of_nonneg_left hu hk,
    mul_le_mul_of_nonneg_right hb (abs_nonneg t)]

def remainder (K M H : ℝ) := K + H*M + (2*K+H*(2*M))*(2*M)

theorem divide {f g h : ℝ → ℝ}
    (hf : Taylor K f) (hg : Taylor M g) (h₀ : g 0 = 1)
    (hh : ∀ t, |t| ≤ 1/2 → |h t| ≤ H)
    (he : ∀ t, |t| ≤ 1/2 → f t = h t*g t) :
    First (remainder K M H) h := by
  have hz : f 0 = h 0 := by rw [he 0 (by norm_num),h₀,mul_one]
  have hi := hh 0 (by norm_num)
  have hH := (abs_nonneg _).trans hi
  have hK := hf.nonneg
  have hM := hg.nonneg
  refine ⟨deriv f 0-h 0*deriv g 0,?_,fun t ht => ?_⟩
  · refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    exact (add_le_add hf.2.1 (mul_le_mul hi hg.2.1 (abs_nonneg _) hH)).trans
      (le_add_of_nonneg_right (by positivity))
  have ha : |h t-h 0| ≤ (2*K+H*(2*M))*|t| := by
    rw [show h t-h 0 = (f t-f 0)-h t*(g t-g 0) by rw [he _ ht,hz,h₀]; ring,
      add_mul,mul_assoc H]
    refine (abs_sub ..).trans ?_
    rw [abs_mul]
    exact add_le_add (hf.change ht) (mul_le_mul (hh _ ht) (hg.change ht) (abs_nonneg _) hH)
  rw [show h t-h 0-(deriv f 0-h 0*deriv g 0)*t =
    ((f t-f 0-deriv f 0*t)-h 0*(g t-g 0-deriv g 0*t))-(h t-h 0)*(g t-g 0)
      by rw [he _ ht,hz,h₀]; ring]
  refine (abs_sub ..).trans ((add_le_add (abs_sub ..) le_rfl).trans ?_)
  rw [abs_mul,abs_mul]
  refine le_trans (add_le_add (add_le_add (hf.2.2 _ ht)
    (mul_le_mul hi (hg.2.2 _ ht) (abs_nonneg _) hH))
    (mul_le_mul ha (hg.change ht) (abs_nonneg _) (by positivity))) ?_
  unfold remainder
  rw [show (2*K+H*(2*M))*|t| *(2*M*|t|) = (2*K+H*(2*M))*(2*M)*t^2
    by rw [← sq_abs t]; ring]
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pressure
end
