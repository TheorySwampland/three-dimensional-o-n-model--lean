module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Forward.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Forward.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Transfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fix a comparison aperture and an interpolation degree before the separation and the lattice spacing are chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource CompactSource Edge cut cut_one cut_zero cut_mem)
open Equator.Quiet.Profile.Price (Paid Hole)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed (Observable)
open Expansion (Series Schedule Segment Line affine raw adjusted weighted response)
open scoped Topology
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Frame} {B C D E K L M N R T H A q b d p a l r x u v w ε σ κ t : ℝ}
    {f g ω : Point 2 → ℝ} {z : Site} {P : Pricing F.ν B}
    {S : Schedule F.ν B}


theorem absorb {m n : ℝ} (hm : m < n) (D : ℝ) :
    ∀ᶠ R : ℝ in atTop, D * R^m ≤ R^n := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr hm)).eventually_ge_atTop D,
    eventually_gt_atTop (0:ℝ)] with R hD hR
  exact (mul_le_mul_of_nonneg_right hD (rpow_nonneg hR.le _)).trans_eq
    (by rw [← rpow_add hR,sub_add_cancel])

theorem add_bounds {m n p : ℝ} (hm : m < p) (hn : n < p) (C D : ℝ) :
    ∀ᶠ R : ℝ in atTop, C*R^m + D*R^n ≤ R^p := by
  filter_upwards [absorb hm (2*C),absorb hn (2*D)] with R hi hj
  linarith only [hi,hj]

theorem choose_degree (hε : 0 < ε) (A : ℝ) :
    ∃ n : ℕ, 2 ≤ n ∧ ∀ R ≥ (1:ℝ),
      R^(1+14*A) * (R^(-ε))^n ≤ R^(-(20:ℝ)) := by
  obtain ⟨j,hj⟩ := exists_nat_gt ((21+14*A)/ε)
  refine ⟨j+2,by omega,fun R hR => ?_⟩
  rw [← rpow_mul_natCast (zero_le_one.trans hR),← rpow_add (zero_lt_one.trans_le hR)]
  apply rpow_le_rpow_of_exponent_le hR
  push_cast
  linarith only [(div_lt_iff₀ hε).mp hj,hε]

structure Short (S : Schedule ν B) (b ε A R : ℝ) : Prop where
  big : 1 ≤ R
  room : 30 ≤ A*(S.σ/2)
  thin : ε ∈ Ioc (0:ℝ) (1/1000)
  series : S.ceiling 0 ≤ R^(3*ε)
  localSeries : 8*S.high^2*(turn S.P S.M)^2 ≤ R^(3*ε)
  residual : S.error*b^(-(10:ℝ)) ≤ R^(3*ε)
  size : S.N*(S.full*b^(-(4:ℝ)))*(S.full*b^(-(4:ℝ)))*S.M^2 ≤ R^(3*ε)

theorem Short.series_le (h : Short S b ε A R) {D : ℝ} (hD : D ≤ R^(3*ε)) :
    D*(R^(-A))^(-(14:ℝ)) ≤ R^(1+14*A) := by
  have hr := zero_lt_one.trans_le h.big
  refine (mul_le_mul_of_nonneg_right hD (rpow_nonneg
    (rpow_nonneg hr.le (-A)) (-(14:ℝ)))).trans ?_
  rw [← rpow_mul hr.le,← rpow_add hr]
  exact rpow_le_rpow_of_exponent_le h.big (by linarith only [h.thin.2])

theorem Short.error_le (h : Short S b ε A R) :
    S.error*b^(-(10:ℝ))*(R^(-A))^(S.σ/2) ≤ R^(-(20:ℝ)) := by
  have hr := zero_lt_one.trans_le h.big
  refine (mul_le_mul_of_nonneg_right h.residual
    (rpow_nonneg (rpow_nonneg hr.le (-A)) (S.σ/2))).trans ?_
  rw [← rpow_mul hr.le,← rpow_add hr]
  exact rpow_le_rpow_of_exponent_le h.big (by linarith only [h.thin.2,h.room])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
