module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Unit.Opening
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Apply the outer bound at a large physical unit. The same
partition factor in the price and in the mean cancels exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Unit

open Real Set Stress.Fixed Critical NonGaussian MeasureTheory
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

namespace Large

variable {p L₀ : ℝ} (h : Large F z f Y M B R P C)
include h

theorem mean (hν : IsFreeBoundaryState betaChi F.ν)
    (hx : Remove.Charged F f z X K R) (ho : Outer.Estimate F.ν p L L₀)
    (ht : L₀ ≤ exp F.t) (hr : L₀ ≤ R/B) :
    |F.mean f (X * F.mask (Outer.hole R) z f (shift z Y))| ≤ L*K*C*P*(R/B)^(-p) := by
  have hb := zero_lt_one.trans_le h.unit
  have hs : (frame F B).ρ ∈ Ioc (0:ℝ) (1/10^10) :=
    ⟨div_pos h.smooth.1 hb,(div_le_self h.smooth.1.le h.unit).trans h.smooth.2⟩
  have hi : L₀ ≤ exp (frame F B).t := by
    rw [Unit.time hb]
    exact ht.trans (le_mul_of_one_le_right (exp_pos _).le h.unit)
  have he := ho (F := frame F B) rfl hs hi z
  rw [Unit.distance hb,h.distance] at he
  have hw := he hr (h.window hν hx)
  change |Source.Expansion.raw (frame F B) (Outer.field (frame F B) (R/B) z (pull F B f))
    (X*shift z Y)| ≤ _ at hw
  rw [outer hb,raw hb] at hw
  have hm := zero_lt_one.trans_le (Frame.mass_one hν h.smooth.1
    h.positive.toCompactSource h.positive.nonneg)
  change |Source.Expansion.raw F f _ / F.mass f| ≤ _
  rw [abs_div,abs_of_pos hm,div_le_iff₀ hm,mul_comm X,
    Source.Expansion.remove_left h.smooth.1 h.positive.toCompactSource,mul_comm _ X]
  exact hw.trans_eq (by ring)

theorem cov (hν : IsFreeBoundaryState betaChi F.ν)
    (hx : Remove.Charged F f z X K R) (ho : Outer.Estimate F.ν p L L₀)
    (ht : L₀ ≤ exp F.t) (hr : L₀ ≤ R/B) :
    |F.covariance f X (F.mask (Outer.hole R) z f (shift z Y))| ≤
      2*L*K*C*P*(R/B)^(-p) := by
  have h₁ := h.mean hν (Remove.Charged.unit F f z R le_rfl) ho ht hr
  rw [one_mul,mul_one] at h₁
  have h₂ := Frame.paid_mean hν h.smooth.1 h.positive.toCompactSource h.positive.nonneg hx.here
  unfold Frame.covariance
  refine (abs_sub ..).trans ?_
  rw [abs_mul]
  exact (add_le_add (h.mean hν hx ho ht hr)
    (mul_le_mul h₂ h₁ (abs_nonneg _) hx.here.nonneg)).trans_eq (by ring)

end Large

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Unit
end
