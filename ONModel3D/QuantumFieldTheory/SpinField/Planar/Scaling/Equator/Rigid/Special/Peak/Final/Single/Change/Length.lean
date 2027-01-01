module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Change.Reading
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At a common physical field the optical lengths differ only in the coefficient of the magnetic point at the insertion. -/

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

variable {ω' : Point 2 → ℝ}


namespace Control

variable (h : Control F s n m k a q t l u C J E K D M L H)
include h


theorem displacement (hf : PositiveSource f B) (hx : IsBoundedObservable X)
    (θ : ℝ) (ω ω' : Point 2 → ℝ) :
    read F u f ω θ X - read F u f ω' θ X =
      -(F.correction u 0 ω-F.correction u 0 ω')*f 0*F.mean f (F.point 0*X) := by
  rw [read_eq h.station.ready.smooth h.station.scalar hf.toCompactSource hx,
    read_eq h.station.ready.smooth h.station.scalar hf.toCompactSource hx]
  ring

theorem point_pair (hf : PositiveSource f B) (hx : x ≠ 0) :
    |F.mean f (F.point 0*F.point x)| ≤ H*weight u x := by
  have hs := h.station
  exact (hs.sensor.pair hs.separation hs.threshold hf hx).trans
    (mul_le_mul h.pair (weight_sq hs.pos _) (by positivity) (zero_le_one.trans h.unit))

theorem length_one (hf : PositiveSource f B)
    (hc : |F.correction u 0 ω - F.correction u 0 ω'| ≤ U) :
    |F.one u 0 f ω - F.one u 0 f ω'| ≤ U*B*H := by
  rw [← left_eq,← left_eq,h.displacement (X := (1 : Observable)) hf (.of_continuous continuous_const),
    mul_one,abs_mul,abs_mul,abs_neg,abs_of_nonneg (hf.range 0).1]
  exact mul_le_mul (mul_le_mul hc (hf.range 0).2 (hf.range 0).1 ((abs_nonneg _).trans hc))
    (h.point hf 0) (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans hc) s.field)

theorem length_joint (hf : PositiveSource f B) (hx : x ≠ 0)
    (hc : |F.correction u 0 ω - F.correction u 0 ω'| ≤ U) :
    |legMean F u f ω x - legMean F u f ω' x| ≤ U*B*(2*H^2)*weight u x := by
  have hu := (abs_nonneg _).trans hc
  have hb := s.field
  have hh := h.unit
  have hw := weight_one h.station.pos x
  rw [leg_eq,leg_eq,sub_sub_sub_comm,← sub_mul,h.displacement hf
    (Source.Insertion.point_bounded h.station.ready.smooth x)]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg (hf.range 0).1,abs_mul]
  have hj := mul_le_mul (mul_le_mul hc (hf.range 0).2 (hf.range 0).1 hu)
    (h.point_pair hf hx) (abs_nonneg _) (mul_nonneg hu hb)
  have hk := mul_le_mul (h.length_one hf hc) (h.point hf x) (abs_nonneg _) (by positivity)
  exact (add_le_add (hj.trans (le_mul_of_one_le_left (by positivity) hh))
    (hk.trans (le_mul_of_one_le_right (by positivity) hw))).trans_eq (by ring)

end Control

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single
end
