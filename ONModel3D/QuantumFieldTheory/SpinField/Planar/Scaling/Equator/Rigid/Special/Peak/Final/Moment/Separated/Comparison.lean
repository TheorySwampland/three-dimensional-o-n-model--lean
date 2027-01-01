module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Separated.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Combine the unnormalized tail estimates with the centered core. The original partition function cancels after this comparison. -/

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
variable {a p α δ t E T U V H : ℝ}
open Asymmetric (vacuum)
open Source.Expansion renaming raw → rawValue

def expense (T U D J K : ℝ) :=
  (Center.total * U^2 * D * J^(5/4:ℝ) + T^3*K) + T^2 * Center.total * D * J^(5/4:ℝ)

theorem expense_pos (ht : 0 < T) (hu : 0 < U) (hd : 0 < D) (hj : 0 < J) (hk : 0 < K) :
    0 < expense T U D J K := by
  have := Center.total_pos
  unfold expense
  positivity

theorem triangle {a b c d e x y z : ℝ}
    (h₁ : |a-b| ≤ x) (h₂ : |b-c*d| ≤ y) (h₃ : |e-d| ≤ z) :
    |a-c*e| ≤ (x+y)+|c| * z := by
  rw [show a-c*e = ((a-b)+(b-c*d))-c*(e-d) by ring]
  refine (abs_sub ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add h₁ h₂)) ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left h₃ (abs_nonneg _)

theorem Core.masked (h : Core F z j f A B C D J K r p) (hc : Gap.Compact.ProductControl F.ν T)
    (ht : 0 < T) (hu : Price.Rate U) (hp : Holes F z (hole r) P) (hs : IsScalarProbe F.A)
    (hα : α ≤ 5/4) (hrate : α ≤ p) :
    |F.mean f (F.mask (hole r) 0 f F.A * F.mask (hole r) z f (shift z F.A)) - vacuum F z| ≤
      expense T U D J K * A^C * P^2 * r^(-α) := by
  have h₁ := change h.sparse hp hu h.far
  rw [h.layout.same h.ratio] at h₁
  have h₂ := h.estimate hc ht hp hs
  have h₃ := h.sparse.mass h.far
  have h₄ := h.layout.vacuum hc hp
  have hM := zero_lt_one.trans_le (Frame.mass_one h.sparse.free h.sparse.smooth.1
    h.sparse.source.toCompactSource h.sparse.source.nonneg)
  have hD := zero_lt_one.trans_le h.sparse.cost
  have hK := zero_lt_one.trans_le h.charge
  have hJ : 0 < J := lt_of_lt_of_le (by norm_num) h.ratio
  have hA := zero_lt_one.trans_le h.sparse.amp
  have hr := zero_lt_one.trans_le h.layout.one
  have hP := (prediction_nonneg ..).trans hp.price
  have hU := hu.pos
  have hT := Center.total_pos
  have hA' : A ≤ A^C := (rpow_one A).symm.le.trans
    (rpow_le_rpow_of_exponent_le h.sparse.amp h.order)
  have hu' : A*(r/J)^(-5/4:ℝ) ≤ A^C*(r^(-α)*J^(5/4:ℝ)) := by
    rw [div_rpow hr.le hJ.le,div_eq_mul_inv,← rpow_neg hJ.le,show -(-5/4:ℝ) = 5/4 by ring]
    exact mul_le_mul hA' (mul_le_mul_of_nonneg_right
      (rpow_le_rpow_of_exponent_le h.layout.one (by linarith only [hα])) (by positivity))
      (by positivity) (by positivity)
  have h₅ := rpow_le_rpow_of_exponent_le h.layout.one (neg_le_neg hrate)
  have he := triangle h₁ h₂ h₃
  change |rawValue F f _ / F.mass f - vacuum F z| ≤ _
  rw [div_sub' hM.ne',mul_comm (F.mass f) (vacuum F z),abs_div,abs_of_pos hM,div_le_iff₀ hM]
  refine he.trans (le_trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right h₄ ((abs_nonneg _).trans h₃))) ?_)
  have h₆ := mul_le_mul_of_nonneg_left hu'
    (show 0 ≤ Center.total*((U*P)^2+T^2*P^2)*D*F.mass f by positivity)
  have h₇ := mul_le_mul_of_nonneg_left h₅
    (show 0 ≤ T^3*P^2*K*A^C*F.mass f by positivity)
  refine le_trans ?_ ((add_le_add h₆ h₇).trans_eq ?_)
  · exact le_of_eq (by ring)
  unfold expense
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Separated
end
