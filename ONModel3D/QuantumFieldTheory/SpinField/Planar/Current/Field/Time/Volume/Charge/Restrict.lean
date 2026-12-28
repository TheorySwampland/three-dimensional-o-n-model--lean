module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Charge.Fare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Linear

/-! Remove the prefixes whose selected mass exceeds the quota.
The cost uses a full second moment and the expected selected mass.
No measurability of the selected weights is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume

open MeasureTheory NonGaussian
open Twist.Row.Retain (Arrival)
open Twist.Row.Label (clock continuous_clock)
open Twist.Row.Label.Moment (see_add)
open Bridge.Chain (see see_mono see_const see_mul)


variable {S : Arrival} {D : Finset Site} {n τ : ℝ} {d : Site → ℝ}
    {a : S.I} {p : S.I → ℝ}

def quota (D : Finset Site) (n : ℝ) (d : Site → ℝ) : Site → ℝ :=
  if ∑ x ∈ D, d x ≤ n then d else 0

theorem quota_bounds (hd : ∀ x ∈ D, 0 ≤ d x ∧ d x ≤ 1) (hn : 0 ≤ n) :
    (∀ x ∈ D, 0 ≤ quota D n d x ∧ quota D n d x ≤ 1) ∧
    ∑ x ∈ D, quota D n d x ≤ n := by
  unfold quota
  split
  · exact ⟨hd,by assumption⟩
  simpa using hn

def entrance (S : Arrival) (D : Finset Site) (a : S.I) (p : S.I → ℝ) :=
  ∑ b ∈ D, Bridge.response S.graph p a (S.P b)

def weighted (S : Arrival) (D : Finset Site) (a : S.I) (p : S.I → ℝ) (d : Site → ℝ) :=
  (∑ x ∈ D, d x) * entrance S D a p

def squared (S : Arrival) (D : Finset Site) (a : S.I) (p : S.I → ℝ) :=
  ∑ b ∈ D, see S.graph p a (S.P b) (fun r => clock S.q D S.P r ^ 2)

theorem entrance_nonneg (S : Arrival) (D : Finset Site) (a : S.I) (p : S.I → ℝ) :
    0 ≤ entrance S D a p := Finset.sum_nonneg fun _ _ => Bridge.response_nonneg ..

theorem squared_nonneg (S : Arrival) (D : Finset Site) (a : S.I) (p : S.I → ℝ) :
    0 ≤ squared S D a p := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

theorem future_quota (hp : 0 ≤ p) (hu : p ≤ S.q) (hd : ∀ x ∈ D, 0 ≤ d x ∧ d x ≤ 1)
    (hn : 0 < n) (ht : 0 < τ) (a : S.I) :
    future S.graph D S.P a p d ≤ future S.graph D S.P a p (quota D n d) +
      (τ / n * weighted S D a p d + τ⁻¹ * squared S D a p) := by
  have he := entrance_nonneg S D a p
  unfold quota weighted
  split
  · have := squared_nonneg S D a p
    have := Finset.sum_nonneg fun i hi => (hd i hi).1
    exact le_add_of_nonneg_right (by positivity)
  rename_i hgt
  rw [show future S.graph D S.P a p 0 = 0 by simp [future], zero_add]
  have hle : τ ≤ τ / n * (∑ x ∈ D, d x) := by
    simpa only [div_mul_cancel₀ _ hn.ne'] using
      mul_le_mul_of_nonneg_left (not_le.mp hgt).le (div_pos ht hn).le
  rw [← mul_assoc]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right hle he) le_rfl)
  rw [future_eq _ _ _ _ hp]
  unfold entrance squared
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [mul_comm τ, ← see_const S.graph hp, ← see_mul,
    ← see_add S.graph _ _ hp (F := fun _ => τ)
      (H := fun r => τ⁻¹ * clock S.q D S.P r ^ 2) continuous_const (continuous_const.mul
      ((continuous_clock S.q D S.P).pow 2))]
  refine see_mono S.graph hp _ _ (continuous_finsetSum _ fun i _ =>
    continuous_const.mul (continuous_const.sub (continuous_apply _)))
    (continuous_const.add (continuous_const.mul ((continuous_clock S.q D S.P).pow 2))) ?_
  intro r _ hr
  have hs := Long.Cone.Calm.one_power (clock_nonneg (hr.trans hu) D S.P)
    ht (show 1 ≤ 2 by decide)
  rw [show 2 - 1 = 1 from rfl, pow_one, div_eq_inv_mul] at hs
  refine le_trans ?_ hs
  exact Finset.sum_le_sum fun i hi => (mul_le_of_le_one_left (sub_nonneg.mpr (hr _))
    (hd i hi).2).trans (sub_le_sub (hu _) le_rfl)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {x : Ω → S.I}
    {q : Ω → S.I → ℝ} {w : Ω → Site → ℝ} {L N U : ℝ}

theorem Dominated.quota (h : Dominated S.graph S.q S.a μ x q) (hq : 0 ≤ S.q)
    (hd : ∀ᵐ ω ∂μ, ∀ i ∈ D, 0 ≤ w ω i ∧ w ω i ≤ 1)
    (hn : 0 < n) (ht : 0 < τ)
    (hl : Paid μ (fun ω => Volume.future S.graph D S.P (x ω) (q ω) (Volume.quota D n (w ω))) L)
    (hw : Paid μ (fun ω => weighted S D (x ω) (q ω) (w ω)) N)
    (hs : squared S D S.a S.q ≤ U) :
    Paid μ (fun ω => Volume.future S.graph D S.P (x ω) (q ω) (w ω)) (L + (τ/n*N + τ⁻¹*U)) := by
  have hr := Paid.sum D (fun b _ => h.read hq (S.P b) ((continuous_clock S.q D S.P).pow 2)
    (fun _ _ _ => sq_nonneg _))
  have hr' := hr.mono (Filter.Eventually.of_forall fun _ => le_rfl) hs
  refine (hl.add ((hw.scale (div_pos ht hn).le).add (hr'.scale (inv_pos.mpr ht).le))).mono ?_ le_rfl
  filter_upwards [h.inside,hd] with ω hp hd'
  exact future_quota hp.1 hp.2 hd' hn ht _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume
end
