module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Supply
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Place the comparison radius between the physical holes and the shared magnetic wall. -/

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

variable {m n p p' y₁ y₂ e j D₀ N Z A : ℝ}

open Stress.Fixed.Gap
open Equator.Quiet.Profile.Insertion (unit_cost expense)
variable {T : Scheme G.ν} {w' : Window} {a' q' M' l' s' : ℝ}

structure Range (m n N : ℝ) : Prop where
  large : 100 ≤ m
  aperture : 1024*m ≤ n
  radius : 1024*n ≤ N

structure Space (F : Frame) (w : Window) (n N : ℝ) : Prop where
  clock : 20*N ≤ F.t
  width : F.ρ ≤ exp (-(20*N))
  hole : w.u ≤ exp (-n)
  inner : lower N ≤ w.f
  outer : 4*w.f ≤ upper N

theorem exp_base (h : 100 ≤ m) : 34 ≤ exp m :=
  le_trans (by linarith only [h] : 34 ≤ m+1) (add_one_le_exp _)

namespace Range
variable (h : Range m n N)
include h

theorem big : 100 ≤ n := by linarith only [h.large,h.aperture]
theorem tall : 100 ≤ N := by linarith only [h.big,h.radius]

theorem aperture_mem (hw : Space F w n N) (hs : Receiver F w S a q M l s)
    (hh : Allow S m) :
    Aperture F w S a q M l s (common S m) (exp (-(2*m))) (exp (-n)) := by
  have hm := h.large
  have hn := h.aperture
  have hN := h.radius
  have ht : common S m ≤ exp (-(2*m)) := Allow.smaller S m
  have hi : 34*exp (-(2*m)) ≤ 1 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]
    exact (exp_base hm).trans (exp_le_exp.mpr (by linarith only [hm]))
  refine ⟨hs,common_eq ..,?_,?_,⟨hw.hole,(exp_le_exp.mpr ?_).trans hh.opening⟩,?_⟩
  · linarith only [hi,exp_pos (-(2*m))]
  · linarith only [ht,hi]
  · linarith only [hm,hn]
  rw [← exp_natCast_mul]
  exact hw.width.trans (exp_le_exp.mpr (by push_cast; linarith only [hm,hn,hN]))

theorem prepare (hw : Space F w n N) :
    m ≤ F.t ∧ F.ρ+exp (-F.t) ≤ mesh N ∧ 640 ≤ exp (-n)*exp F.t := by
  have hm := h.large
  have hn := h.aperture
  have hN := h.radius
  have ht := hw.clock
  refine ⟨by linarith only [hm,hn,hN,ht],?_,?_⟩
  · have hh := (Size.exact_exp (-(20*N))).add (Size.exact_exp (-F.t))
      (e := -(10*N)) (by linarith only [h.tall]) (by linarith only [h.tall,ht])
    exact (add_le_add hw.width le_rfl).trans hh.le
  rw [← exp_add]
  exact le_trans (by linarith only [hm,hn,hN,ht] : 640 ≤ -n+F.t+1) (add_one_le_exp _)

theorem grid :
    2*mesh N ≤ 1 ∧ mesh N ≤ exp (-n)/8 ∧ 1 ≤ upper N ∧ exp (-(N/2)) ∈ Ioc (0:ℝ) 1 := by
  have hm := h.large
  have hn := h.aperture
  have hN := h.radius
  have ht := h.tall
  refine ⟨?_,?_,one_le_exp (by linarith only [ht]),exp_pos _,
    exp_le_one_iff.mpr (by linarith only [ht])⟩
  · rw [mesh,exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]
    linarith only [ht,add_one_le_exp (10*N)]
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 8),mesh]
  apply le_trans (mul_le_mul_of_nonneg_left (by linarith only [exp_base hm] : 8 ≤ exp m)
    (exp_pos _).le)
  rw [← exp_add,exp_le_exp]
  linarith only [hm,hn,hN]

end Range

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
