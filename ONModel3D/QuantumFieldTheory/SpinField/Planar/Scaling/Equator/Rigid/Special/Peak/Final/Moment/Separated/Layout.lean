module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Separated.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Separated.Target
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Remove.Guard
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A standard lower bound on the three physical distances controls both the disjoint support of the holes and the integer separation of the prediction cubes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Separated

open Filter Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Tail
open Price (Hole Paid)

variable {F : Frame} {X Y : Observable} {f g : Point 2 → ℝ}
    {z j : Site} {A B C D J K L M P R k u v w : ℝ}
open Stress.Fixed.Construction
open Gap.Infinity (reduced)
open Source.Tail.Outer (hole index)
variable {r : ℝ} {ν : Mesh.Grid.Law}

structure Layout (F : Frame) (z j : Site) (r : ℝ) : Prop where
  size : 10^10 ≤ r
  time : 10^6 ≤ exp F.t
  smooth : F.ρ ∈ Ioc (0:ℝ) (1/10^10)
  apart : r ≤ ‖F.position z‖
  left : r/2 ≤ ‖F.position j‖
  right : r/2 ≤ dist (F.position z) (F.position j)

theorem dist_site (F : Frame) (i j : Site) :
    dist (F.position i) (F.position j)*exp F.t = dist i j := by
  rw [dist_eq_norm,dist_eq_norm,sub_eq_add_neg,← Frame.position_neg,← Frame.position_add,
    Frame.position_norm,div_mul_cancel₀ _ (exp_pos _).ne',sub_eq_add_neg]

namespace Layout

variable (h : Layout F z j r)
include h

theorem one : 1 ≤ r := le_trans (by norm_num) h.size

theorem outer : Center.Window F r := ⟨h.time,h.one,h.smooth⟩

theorem small : Center.Window F (hole r) :=
  ⟨h.time,by unfold hole; linarith only [h.size],h.smooth⟩

theorem index_two : 5 ≤ index F r := by
  have he := h.small.inner.2.2
  unfold index
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  linarith only [h.small.large,he]

theorem center_two : 5 ≤ Count.inner (exp F.t) r := by
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  linarith only [h.outer.large,h.outer.inner.2.2]

theorem center_margin (hJ : 10^6 ≤ J) :
    4*(r/J)+4*hole r < r/2 := by
  have h₁ := div_le_div_of_nonneg_left (zero_le_one.trans h.one)
    (by norm_num : (0:ℝ) < 10^6) hJ
  unfold hole
  linarith only [h₁,h.size]

theorem same (hJ : 10^6 ≤ J) (f : Point 2 → ℝ) :
    F.removed (r/J) j (empty F z (hole r) f) = F.removed (r/J) j f := by
  have hu := zero_lt_one.trans_le h.small.scale
  have hr := zero_lt_one.trans_le h.one
  have hj : 0 < J := lt_of_lt_of_le (by norm_num) hJ
  funext y
  by_cases he : 4*(r/J) ≤ ‖y-F.position j‖
  · simp only [Frame.removed,Insertion.cut_zero (div_pos hr hj) he,mul_zero]
  rw [← dist_eq_norm] at he
  have h₁ : 4*hole r ≤ ‖y-F.position 0‖ := by
    rw [Frame.position_zero,← dist_eq_norm]
    have ht := dist_triangle_left (F.position j) 0 y
    rw [dist_zero_right (F.position j)] at ht
    linarith only [he,h.left,h.center_margin hJ,ht]
  have h₂ : 4*hole r ≤ ‖y-F.position z‖ := by
    rw [← dist_eq_norm]
    linarith only [he,h.right,h.center_margin hJ,dist_triangle_left (F.position z) (F.position j) y]
  simp only [empty,Frame.removed,Frame.blank,Pi.sub_apply,Insertion.cut_zero hu h₁,
    Insertion.cut_zero hu h₂,mul_zero,sub_zero]

theorem holes (hx : IsBoundedObservable F.A) (hs : DependsOn F.A (box (index F r) : Set Site))
    (hp : prediction F.A (index F r) ≤ P) : Holes F z (hole r) P := by
  refine ⟨zero_lt_one.trans_le h.small.scale,by unfold hole; linarith only [h.apart,h.size],
    h.index_two,fun b hb => ?_,hx,hs,hp⟩
  exact Source.Tail.Band.fits h.small.tolerance (zero_lt_one.trans_le h.small.scale) b hb

end Layout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Separated
end
