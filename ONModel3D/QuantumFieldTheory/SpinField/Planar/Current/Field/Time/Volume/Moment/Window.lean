module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Moment.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Charge.Fare

/-!
# Nearby marks at a stopped prefix

The center and radius of the neighborhood may be chosen after the
prefix, separately for each true endpoint. The same continuous
ceiling controls the integral on the initial graph. The payment
does not require a measurable selection of centers or radii.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Moment

open MeasureTheory NonGaussian
open Bridge.Chain (see)
open Twist.Row.Retain (Arrival)
open Relative (duration)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ F Y : ℝ}
    {S : Arrival} {N k i d B : ℕ}

theorem Bounds.padded (h : Bounds ν ρ N F S k) (hf : 0 ≤ F)
    (hd : B+2 ≤ 2^d) (hi : i+d ≤ k)
    (hy : ((2:ℝ)^k/2^(i+d))^(3/(N:ℝ)) * duration ν ρ (i+d) ≤ Y) :
    ∃ H : (S.I → ℝ) → ℝ,
      Local S.q (box (3*2^k)) S.P (B*2^i+2*2^i) H ∧
        paidClock S (box (3*2^k)) H ≤ F * Y * S.row k := by
  obtain ⟨H,hH,hb⟩ := h.near _ hi
  have he : B*2^i+2*2^i ≤ 2^(i+d) := by
    rw [← add_mul, pow_add, mul_comm ((2:ℕ)^i)]
    exact Nat.mul_le_mul_right _ hd
  refine ⟨H,⟨hH.smooth,hH.nonneg,fun r hr hr' n hn => hH.cover r hr hr' n (hn.trans he)⟩,?_⟩
  rw [mul_assoc F _ (duration ν ρ (i+d))] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy hf) (row_nonneg _ _))

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : Ω → S.I} {p : Ω → S.I → ℝ} {w : Ω → Site → ℝ}
    {R : Ω → Site → ℕ}

theorem Bounds.paid_near (h : Bounds ν ρ N F S k) (hi : i ≤ k)
    (hq : 0 ≤ S.q) (hp : Dominated S.graph S.q S.a μ a p)
    (hw : ∀ᵐ ω ∂μ, ∀ x ∈ box (3*2^k), 0 ≤ w ω x ∧ w ω x ≤ 1)
    (hr : ∀ᵐ ω ∂μ, ∀ b ∈ box (3*2^k), R ω b ≤ 2^i)
    (x : Ω → Site → Site) :
    Paid μ (fun ω => ∑ b ∈ box (3*2^k), see S.graph (p ω) (a ω) (S.P b)
      (fun r => visits (fun j : ↥(box (3*2^k)) =>
        w ω j.val * (p ω (S.P j.val) - r (S.P j.val))) Subtype.val (R ω b) (x ω b)))
      (F * ((2:ℝ)^k/2^i)^(3/(N:ℝ)) * duration ν ρ i * S.row k) := by
  obtain ⟨H,hH,hb⟩ := h.near i hi
  refine (Paid.sum (box (3*2^k)) (fun b _ =>
    hp.read hq (S.P b) hH.smooth hH.nonneg)).mono ?_ hb
  filter_upwards [hp.inside,hw,hr] with ω hu hv hR
  refine Finset.sum_le_sum fun b hb' =>
    Bridge.Chain.see_mono S.graph hu.1 _ _ ?_ hH.smooth
      (fun r hr₀ hle => hH.residual hu.2 hr₀ hle hv _ (hR _ hb') _)
  unfold visits
  exact continuous_finsetSum _ fun j _ =>
    (continuous_const.mul (continuous_const.sub (continuous_apply _))).mul continuous_const

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Moment
end
