module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Quote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Remove.Stage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The off-grid magnetic sensor and the remote insertion use compatible auxiliary masks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source Source.Tail
open Price (Paid)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Frame} {z : Site}
    {f g : Point 2 → ℝ} {X Y : Observable}
    {A B C D H J K L M N R T U a b d k p q s u v w ε : ℝ}

open Source.Insertion (cov)
open Source.Expansion (Series Family measured affine)
open Equator.Quiet.Profile.Insertion (Pricing)
variable {P : Pricing F.ν B} {V W : Family}

open Transport.Gradient (Input fee)
open Expansion (Schedule bill actual corrected)
variable {x l t r : ℝ} {ω : Point 2 → ℝ} {S : Schedule F.ν B}

open QFTInfra.LatticeMaximalCorrelation (shift_zero)
open scoped Classical

structure Opening (F : Frame) {B : ℝ} (S : Schedule F.ν B) (z : Site) (ω : Point 2 → ℝ)
    (X : Observable) (a l q x b u R ε U C A : ℝ) : Prop where
  stage : Stage F S z ω a l q x b u l R ε
  budget : Quote S b U C R A ε
  probe : Input F S.P X 3 (3/4) U C S.P.K
  small : U*F.ρ ≤ l
  radius : l ≤ R^(-A)

def masked (F : Frame) (X : Observable) (r : ℝ) : Family :=
  fun f => F.mask r 0 f X

namespace Opening

variable (h : Opening F S z ω X a l q x b u R ε U C A)
include h

theorem span : b ≤ wall S b := by
  have hb := h.stage.aperture.1
  unfold wall
  linarith only [hb,S.T.margin_mul hb.le]

theorem small_wall : 8*wall S b ≤ 1 := by
  unfold wall
  linarith only [h.stage.tiny]

theorem direction : R^(-A) ∈ Icc l b := ⟨h.radius,h.budget.low⟩

theorem support :
    DependsOn X (box (Count.inner (exp F.t) (R^(-A))) : Set Site) := by
  have hi := h.small.trans h.radius
  exact h.probe.localize.mono (Finset.coe_subset.mpr (Cut.box_subset
    (Nat.floor_mono (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hi (by norm_num : (0:ℝ) ≤ 64)) (exp_pos _).le))))

theorem sensor_pole :
    Pole F S.P b 0 (masked F X (R^(-A))) (cutCost R ε A) := by
  have hb : b ≤ 1 := by linarith only [h.stage.aperture.2]
  have hd := h.budget.low
  have ht := h.stage.ready.extend h.radius (by linarith only [hd,h.stage.aperture.2])
  have hm := Tail.post ht hd h.probe.bounded h.support 0
  rw [shift_zero] at hm
  refine ⟨_,_,_,_,0,hm,hm,?_,fun f => by simp [masked]⟩
  simp only [abs_zero,mul_zero,zero_mul,add_zero]
  have hx := h.probe.price _ ⟨h.small.trans h.radius,hd.trans hb⟩
  have hy := rpow_le_rpow_of_exponent_ge ht.positive (hd.trans hb)
    (by norm_num : -(7:ℝ) ≤ -(3/4:ℝ))
  refine (mul_le_mul_of_nonneg_left hx S.P.wall.pos.le).trans ?_
  rw [← mul_assoc]
  have hr := zero_lt_one.trans_le h.budget.big
  exact mul_le_mul h.budget.spin hy (rpow_nonneg ht.positive.le _) (by unfold nominal; positivity)

end Opening

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far
end
