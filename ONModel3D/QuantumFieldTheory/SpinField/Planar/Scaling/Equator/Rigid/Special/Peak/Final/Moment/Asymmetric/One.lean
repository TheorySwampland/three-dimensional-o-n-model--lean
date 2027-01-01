module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Reading
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single physical scalar depends on the optical correction at its
own mark only. Fill the unused correction by that same value. -/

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

namespace Context

variable (x : Context F h w M a q p D l ε A β C K)
include x

theorem beta : β ≤ K*A^C :=
  (show β ≤ β^11 by simpa using pow_le_pow_right₀ x.limit.unit (by norm_num : 1 ≤ (11:ℕ))).trans x.fee

theorem local_one (hf : PositiveSource f B) (hg : Decay S.σ A c f) (hH : 1 ≤ H)
    (hz : |F.correction 1 z ω| ≤ H*a) (hv : v ∈ Icc l w.u) :
    |F.one v z f ω| ≤ K*A^C*a*H := by
  have he := x.fixed.price hf ⟨hv.1,hv.2.trans x.small_sensor⟩
    (zero_le_one.trans x.limit.source) (regular hg x.limit.source x.opening.small _) hH hz false
  have h₁ := he.mono (mul_le_mul_of_nonneg_right (x.limit.localPrice.trans x.beta)
    (zero_le_one.trans hH))
  have h₂ : |F.mean f (leg F a v z f ω)| ≤ K*A^C*H :=
    Frame.paid_mean S.P.free x.fine.1 hf.toCompactSource hf.nonneg h₁
  have ha := x.slice.size
  rw [leg,Source.Insertion.mean_smul,abs_mul,abs_of_pos (inv_pos.mpr ha),
    inv_mul_le_iff₀ ha] at h₂
  exact h₂.trans_eq (by ring)

theorem far_one (hf : PositiveSource f B) (hg : Decay S.σ A c f)
    (hr : ‖F.position z‖ ∈ Icc (K*A^C*depth c) (6*w.L)) (hH : 1 ≤ H)
    (hz : |F.correction 1 z ω| ≤ H*a) (hv : v ∈ Icc l w.u) :
    |F.one v z f ω| ≤ K*A^C*a*H*‖F.position z‖^(-4-8*(8*ε)) := by
  let ω' := fun _ : Point 2 => ω (F.position z)
  have hh : |F.correction 1 0 ω'| ≤ H*a := hz
  have h₀ : F.one v z f ω = F.one v z f ω' := rfl
  have hc := x.chart hf hg hr hH hh hz hv hv
  have hj := (pow_le_pow_right₀ x.limit.unit (by norm_num : 5 ≤ (11:ℕ))).trans x.fee
  have hp := x.limit.pos.trans_le x.beta
  have ha := x.slice.size
  have ht := zero_lt_one.trans_le hH
  rw [h₀]
  exact hc.true_one.trans (mul_le_mul
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj ha.le) ht.le)
    hc.end_rate hc.result_pos.le (by positivity))

end Context

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end
