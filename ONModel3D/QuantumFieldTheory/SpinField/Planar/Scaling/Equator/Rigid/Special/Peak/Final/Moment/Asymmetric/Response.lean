module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Transfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The one-point estimate follows by treating the first observation
as the unit scalar. The counterterm of the remote mark is paid separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric

open Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Lattice (Window)
open Source.Cloud (leg)
open Source.Insertion (cov)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {G : Primitive.Control}
    {A B M a q p D l m e K C δ R u v σ d H : ℝ} {w : Window} {c : Point 2}
    {z : Site} {f g ω : Point 2 → ℝ}

open Source.Tail
open Equator.Quiet.Profile.Price (Paid)
variable {X Y Z : Observable} {t k s J L P : ℝ}
    {n i j : ℕ}

open Source.Tail.Outer (field hole index region blank_commute)
open Source.Tail.Center (extra signal)
variable {W : ℝ}

open Moment.Unit (frame pull)
open Source.Tail.Band (Allow)
variable {U T : ℝ}

variable {V : ℝ}

open Gap.Infinity (reduced reduced_bounded pairing_average mean_average shift_scalar)
variable {I O b r : ℝ} {g₀ : Point 2 → ℝ}

open Source.Lattice (siteAt)
open Source.Tail.Band (Guard fits)
open Equator.Quiet.Profile.Insertion (cut cut_one cut_zero cut_mem)
open QFTInfra.LatticeMaximalCorrelation (shift_zero)
variable {f₀ : Point 2 → ℝ} {α β δ₀ η θ : ℝ}

open Fee (masked)
open Source.Reference (scalar)
open Source.Tail.Remove (Watch Observer Charged)
variable {S : Shell F.ν B G} {ε δ' p' r₀ N Q : ℝ}

variable {h : Rule S}

namespace Chart

variable (x : Chart F h w M a q p D l ε f ω z c A β d R H u v)
include x

theorem branch : d = β ∨ d = depth c := by
  rcases le_total (depth c) β with hv|hv
  · exact Or.inl (x.scale.trans (max_eq_left hv))
  exact Or.inr (x.scale.trans (max_eq_right hv))

theorem single : |F.mean f (masked F a R z f)| ≤ β^4*result ε R := by
  rcases x.branch with hd|hd
  · have he := x.plain hd (Remove.Charged.unit F f z R le_rfl)
    rw [one_mul,mul_one] at he
    exact he
  have hi : core F c d h.J f ≤ f :=
    fun y => mul_le_of_le_one_right (x.source.nonneg _) (cut_mem _ _).2
  have he := (x.focus hd x.source le_rfl hi).single
  have hp := x.discounted zero_le_one
  rw [mul_one,mul_one] at hp
  exact he.trans (hp.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ x.limit.unit (by norm_num : 3 ≤ (4:ℕ))) x.result_pos.le))

theorem single_charge : |F.mean f (leg F a v z f ω)| ≤ β^5*H*result ε R := by
  have hi := Frame.paid_mean S.P.free x.fine.1 x.source.toCompactSource x.source.nonneg x.distant
  have hg := (x.distant.apply x.farMask).bounded
  rw [Source.Insertion.mean_sub (Frame.covered_weight x.fine.1 x.source.toCompactSource)
    hg x.farMask.bounded] at hi
  have he := (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans hi)).trans
    (add_le_add le_rfl x.single)
  have hu := x.limit.unit
  have hv := x.limit.large
  have h₁ := pow_le_pow_right₀ hu (by norm_num : 1 ≤ (4:ℕ))
  rw [pow_one] at h₁
  have h₂ := le_mul_of_one_le_right (pow_nonneg x.cost.le 4) x.height
  have h₃ := mul_le_mul_of_nonneg_right (show 2 ≤ β by linarith only [hv])
    (mul_nonneg (pow_nonneg x.cost.le 4) x.fee_pos.le)
  have hh : β*H+β^4 ≤ β^5*H := by
    linarith only [h₂,h₃,mul_le_mul_of_nonneg_right h₁ x.fee_pos.le]
  exact he.trans (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hh x.result_pos.le)

theorem true_one : |F.one v z f ω| ≤ β^5*a*H*result ε R := by
  have he := x.single_charge
  have hp := x.slice.size
  rw [leg,Source.Insertion.mean_smul,abs_mul,abs_of_pos (inv_pos.mpr hp),
    inv_mul_le_iff₀ hp] at he
  exact he.trans_eq (by ring)

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end
