module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Line.Increment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Subtract the product of means after interpolation. This retains a uniform modulus at small distances, without differentiating the scalar inside its own aperture. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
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

open Equator.Quiet.Profile.Transport
open Source.Representation
open Source.Lattice (siteAt)
open Equator.Quiet.Profile.Insertion (expense)
open StatisticalMechanics
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Equator.Quiet.Profile.Insertion (cut_mem cut_one cut_zero)
open Source
open Source.Representation.Wall (width δ μ span)
variable {s : Schedule F.ν B} {n m k : ℕ} {E J η : ℝ}
open Pressure (Small Power)
open Source.Expansion (affine_blank)
variable {θ : ℝ}

private theorem split_product {b b' c c' p q s t : ℝ} (hb : |b| ≤ p) (hc : |c'| ≤ q)
    (hs : |b-b'| ≤ s) (ht : |c-c'| ≤ t) :
    |b*c - b'*c'| ≤ p*t + s*q := by
  rw [show b*c-b'*c' = b*(c-c')+(b-b')*c' by ring]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
  · exact mul_le_mul hb ht (abs_nonneg _) ((abs_nonneg _).trans hb)
  exact mul_le_mul hs hc (abs_nonneg _) ((abs_nonneg _).trans hs)


namespace Control

variable (h : Control F s n m k a q t l u C J E K D M L H)
include h


theorem actual_one (hf : PositiveSource f B) (hr : Regular s f) (hc : Counts F s u a D ω) :
    |F.one u 0 f ω| ≤ H*a :=
  (h.station.mean hf hr hc.1).trans (mul_le_mul_of_nonneg_right h.left h.station.slice.size.le)

theorem actual_joint (hf : PositiveSource f B) (hr : Regular s f) (hc : Counts F s u a D ω)
    (hx : x ≠ 0) : |legMean F u f ω x| ≤ 2*H^2*a*weight u x := by
  have hw := weight_one h.station.pos x
  have hh := h.unit
  have ha := h.station.slice.size
  rw [leg_eq]
  refine (abs_sub ..).trans ?_
  have hi := (h.station.read_bound hf hr hc.1 hc.2 hx).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h.joint ha.le) (zero_le_one.trans hw))
  have hj := h.actual_one hf hr hc
  rw [abs_mul]
  refine le_trans (add_le_add (hi.trans (le_mul_of_one_le_left (by positivity) hh))
    ((mul_le_mul hj (h.point hf _) (abs_nonneg _) (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) hw))) ?_
  exact le_of_eq (by ring)

omit h in
theorem at_zero (hf : Base s f) : Regular s f := by
  intro y hy
  exact (hf.regular y hy).trans (mul_le_mul_of_nonneg_right
    (sub_le_self _ zero_le_one) (by positivity))

theorem change (hf : Base s f) (hg : Increment g) (hc : Counts F s u a D ω)
    (hx : x ≠ 0) (hd : d ∈ Icc (0:ℝ) (1/4)) :
    |legMean F u (affine f g d) ω x - legMean F u f ω x| ≤
      3*H^3*a*weight u x*d := by
  have h₁ := hf.increment hg ⟨hd.1,by linarith only [hd.2]⟩ (d := d)
  have hv := h.actual_one h₁.1 h₁.2 hc
  have hw := weight_one h.station.pos x
  have hh := h.unit
  have ha := h.station.slice.size
  have hp := hd.1
  have hi := h.joint_change hf hg hc hx hd
  rw [leg_eq,leg_eq,sub_sub_sub_comm]
  refine (abs_sub ..).trans ?_
  have hj := split_product hv (h.point hf.positive x) (h.one_change hf hg hc hd)
    (h.point_change hf hg x hd)
  exact (add_le_add (hi.trans (le_mul_of_one_le_left (by positivity) hh))
    (hj.trans (le_mul_of_one_le_right (by positivity) hw))).trans_eq (by ring)

end Control

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single
end
