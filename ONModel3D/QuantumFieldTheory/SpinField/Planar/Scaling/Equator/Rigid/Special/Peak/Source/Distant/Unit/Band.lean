module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Unit.Aperture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Band.Source
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Only the annuli outside the change of unit need a decay bound.
The field and the exponential price are both read in the original
frame, with the same finite graph as in the scaled calculation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Unit

open Real Set Stress.Fixed Critical MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open Selection.Speed (spacing)

variable {F : Frame} {B d r u v w b M C a q l σ K H E x : ℝ} {z : Site}
    {f g ω : Point 2 → ℝ}

open Source.Tail
open Source.Tail.Band (Allow)
open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.LatticeMaximalCorrelation (shift)
variable {R : ℝ}
variable {L J P N : ℝ} {X Y : Observable}

def Sparse (B : ℝ) (f : Point 2 → ℝ) : Prop :=
  ∀ s ≥ (1:ℝ), ∀ y : Point 2, B*s ≤ ‖y‖ → (B*s)^3*f y ≤ s^(-5/4:ℝ)

theorem Sparse.blank (h : Sparse B f) (hf : 0 ≤ f) (hb : 1 ≤ B)
    (F : Frame) (R : ℝ) (z : Site) : Sparse B (Outer.field F R z f) := by
  intro s hs y hy
  exact (mul_le_mul_of_nonneg_left (Frame.blank_le hf F _ _ y)
    (pow_nonneg (zero_le_one.trans (one_le_mul_of_one_le_of_one_le hb hs)) _)).trans (h s hs y hy)

theorem profile_band (h : Allow F.ν M C) (ht : 0 ≤ F.t) (hρ : F.ρ ∈ Ioc (0:ℝ) 1)
    (hf : PositiveSource f M) (hm : 1 ≤ M) (hb : 1 ≤ B) (hp : Sparse B f)
    (hu : 1 ≤ u) (hv : v ∈ Icc u (2*u))
    {D : Finset Site} (hd : (frame F B).CoversField ((frame F B).band u v 0 (pull F B f)) D) :
    Price.mean D ((frame F B).site ((frame F B).removed u 0 (pull F B f)))
      (fun σ => |(frame F B).weight ((frame F B).band u v 0 (pull F B f)) σ-1|) ≤
      C * u^(-5/4:ℝ) := by
  have hB := zero_lt_one.trans_le hb
  have hs := one_le_mul_of_one_le_of_one_le hb hu
  have ha := zero_lt_one.trans_le hs
  have hj := zero_lt_one.trans_le hu
  have hw : B*v ∈ Icc (B*u) (2*(B*u)) :=
    ⟨mul_le_mul_of_nonneg_left hv.1 hB.le,by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hv.2 hB.le⟩
  have hg := hf.band F 0 ha hw.1
  rw [band hB] at hd
  rw [band hB,weight hB,truncated hB,site hB]
  refine h rfl ht hρ (hf.removed F (B*u) 0) hg.toCompactSource hg.nonneg (B*u) hs _
    ⟨by positivity,rpow_le_one_of_one_le_of_nonpos hu (by norm_num)⟩ ?_ 0
    (fun y hy => (Band.placement ha hw _ _ _ y hy).2) D (covers hB hd)
  intro y
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hm)
  by_cases hy : F.band (B*u) (B*v) 0 f y = 0
  · rw [hy,mul_zero]; positivity
  have hy' := (Band.placement ha hw _ _ _ y hy).1
  rw [Frame.position_zero,dist_zero_right] at hy'
  exact (mul_le_mul_of_nonneg_left (Band.upper hf F 0 _ _ y) (by positivity)).trans (hp _ hu y hy')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Unit
end
