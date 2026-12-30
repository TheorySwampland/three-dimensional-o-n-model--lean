module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Point.Seed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Point.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose the wall and source estimates once, before the smoothing
width or any test is chosen. The initial hole is a fixed multiple
of the physical smoothing radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion

open NonGaussian MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point)

structure Pricing (ν : ProbabilityMeasure (SpinConfiguration 2)) (B : ℝ) where
  A : ℝ
  C : ℝ
  L : ℝ
  U : ℝ
  K : ℝ
  n : ℕ
  l : ℕ
  free : IsFreeBoundaryState betaChi ν
  wall : Price.Rate A
  field : LocalCost ν B C n
  sensor : SensorCost ν B L l
  spin : SensorWall ν U K

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B : ℝ}

theorem pricing (hν : IsFreeBoundaryState betaChi ν) (hB : 0 ≤ B) :
    Nonempty (Pricing ν B) := by
  obtain ⟨A,hA⟩ := Price.rate
  obtain ⟨C,n,hC⟩ := local_cost hν hB
  obtain ⟨L,l,hL⟩ := sensor_cost hν hB
  obtain ⟨U,K,h⟩ := sensor_wall hν
  exact ⟨⟨A,C,L,U,K,n,l,hν,hA,hC,hL,h⟩⟩

def Pricing.size (P : Pricing ν B) := max (max 1 P.n) P.l

namespace Frame

structure Ready (F : Frame) {B : ℝ} (P : Pricing F.ν B) (d : ℝ) : Prop where
  time : 0 ≤ F.t
  smooth : 0 < F.ρ
  fine : (P.size:ℝ) ≤ F.ρ * exp F.t
  room : P.U * F.ρ ≤ d
  small : 8*d ≤ 1

variable {F : Frame} {P : Pricing F.ν B} {u d : ℝ}

theorem Ready.large (h : F.Ready P d) : 1 ≤ F.ρ * exp F.t := by
  have he : 1 ≤ P.size := (le_max_left ..).trans (le_max_left ..)
  exact (show (1:ℝ) ≤ P.size by exact_mod_cast he).trans h.fine

theorem Ready.radius (h : F.Ready P d) : F.ρ ≤ P.U * F.ρ :=
  le_mul_of_one_le_left h.smooth.le (by linarith only [P.spin.size])

theorem Ready.positive (h : F.Ready P d) : 0 < d :=
  (h.smooth.trans_le h.radius).trans_le h.room

theorem Ready.sensor_size (h : F.Ready P d) : P.l ≤ ⌈2*F.ρ*exp F.t⌉₊ := by
  have he : (P.l:ℝ) ≤ P.size := Nat.cast_le.mpr (le_max_right ..)
  apply (Nat.cast_le (α := ℝ)).mp
  refine le_trans ?_ (Nat.le_ceil _)
  linarith only [he,h.fine,h.large]

theorem Ready.corridor (h : F.Ready P d) : F.Corridor (P.U*F.ρ) d P.n := by
  have he := mul_le_mul_of_nonneg_right P.spin.size (mul_pos h.smooth (exp_pos F.t)).le
  have hl : (P.n:ℝ) ≤ P.size := Nat.cast_le.mpr ((le_max_right ..).trans (le_max_left ..))
  refine ⟨h.smooth.trans_le h.radius,h.room,h.small,by linarith only [he,h.large],
    ⟨h.smooth,?_⟩,(Nat.cast_le (α := ℝ)).mp ?_⟩
  · linarith only [mul_le_mul_of_nonneg_right P.spin.size h.smooth.le,h.smooth]
  refine le_trans ?_ (Nat.le_ceil _)
  linarith only [hl,h.fine,he,h.large]

theorem Ready.point (h : F.Ready P d) (hu : u ∈ Icc (P.U*F.ρ) d) :
    let n := Count.inner (exp F.t) u
    F.Covers 0 (box n) ∧
    prediction (F.point 0 - F.bare) n ≤ P.K * (F.ρ/u) * u^(-(3/4:ℝ)) ∧
    prediction (F.point 0) n ≤ P.K * u^(-(3/4:ℝ)) :=
  P.spin.compare rfl h.time h.smooth h.smooth h.large
    ⟨(h.smooth.trans_le h.radius).trans_le hu.1,by linarith only [hu.2,h.small]⟩ hu.1 (by simp)

theorem Ready.support (h : F.Ready P d) :
    DependsOn (F.point 0) (box (Count.inner (exp F.t) (P.U*F.ρ)) : Set Site) :=
  point_support h.smooth (h.point ⟨le_rfl,h.room⟩).1

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion
end
