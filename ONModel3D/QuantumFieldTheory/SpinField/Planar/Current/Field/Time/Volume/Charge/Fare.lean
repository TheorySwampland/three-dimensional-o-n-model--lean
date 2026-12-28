module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Far

/-! Integrating a marked tuple at a stopping rule. The same
short translation is used for every prefix. The ordered pairs with
equal labels and distinct labels are charged separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume

open MeasureTheory NonGaussian
open Twist.Row.Retain (Arrival)
open Bridge.Chain (see)
open scoped Classical


variable {S : Arrival} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : Ω → S.I} {p : Ω → S.I → ℝ} {D : Finset Site} {n V : ℝ}

theorem Dominated.fare (h : Dominated S.graph S.q S.a μ a p) (hq : 0 ≤ S.q)
    (hV : 0 ≤ V) (hn : 0 ≤ n) (D : Finset Site) (f : Site → Site) (m : ℕ) :
    Paid μ (fun ω => Volume.fare S D (p ω) f (a ω) m V n)
      (Volume.fare S D S.q f S.a m V n) := by
  have h₁ := Paid.sum D (fun x _ => h.leg hq (S.P x))
  have h₂ := Paid.sum D (fun x _ => h.point hq (S.P (f x)) (S.P x))
  have h₃ := Paid.sum D (fun x _ =>
    Paid.sum D (fun y _ => h.point hq (S.P (f y)) (S.P x)))
  unfold Volume.fare fee
  exact ((h₁.scale (by norm_num : (0:ℝ) ≤ 8)).scale (by positivity)).add
    ((((h₂.scale (by norm_num : (0:ℝ) ≤ 512)).scale (by positivity)).add
      ((h₃.scale (by norm_num : (0:ℝ) ≤ 512)).scale (by positivity))).scale (by positivity))

def row (S : Arrival) (D : Finset Site) : ℝ :=
  ∑ b ∈ D, Bridge.response S.graph S.q S.a (S.P b)

def paidClock (S : Arrival) (D : Finset Site) (H : (S.I → ℝ) → ℝ) : ℝ :=
  ∑ b ∈ D, see S.graph S.q S.a (S.P b) H

def due (m : ℕ) (ε r h count part : ℝ) :=
  ε * r + ((m:ℝ)+2)^2 * h + (ε^(m+1))⁻¹ * (count * part)

theorem Dominated.future (h : Dominated S.graph S.q S.a μ a p)
    (hq : 0 ≤ S.q) (hu : S.q ≤ 1)
    {B ℓ : ℕ} {H : (S.I → ℝ) → ℝ} {d : Ω → Site → ℝ} {ε : ℝ}
    (hL : Local S.q D S.P (B*ℓ+2*ℓ) H)
    (hd : ∀ᵐ ω ∂μ, ∀ x ∈ D, 0 ≤ d ω x ∧ d ω x ≤ 1)
    (hB : 1 ≤ B) (hℓ : 1 ≤ ℓ) (hε : 0 < ε) (m : ℕ) (F : ℝ)
    (hf : ∀ b ∈ D, Paid μ (fun ω =>
      spaced S.graph (a ω) (S.P b) D S.P (p ω) (d ω) (S.loc (S.P b)) (m+2) B ℓ) F) :
    Paid μ (fun ω => Volume.future S.graph D S.P (a ω) (p ω) (d ω))
      (due m ε (row S D) (paidClock S D H) D.card F) := by
  have hr := Paid.sum D (fun b _ => h.leg hq (S.P b))
  have hc := Paid.sum D (fun b _ => h.read hq (S.P b) hL.smooth hL.nonneg)
  have hm := Paid.sum D hf
  rw [Finset.sum_const,nsmul_eq_mul] at hm
  refine (((hr.scale hε.le).add (hc.scale (sq_nonneg ((m:ℝ)+2)))).add
    (hm.scale (by positivity : 0 ≤ (ε^(m+1))⁻¹))).mono ?_ le_rfl
  filter_upwards [h.inside,hd] with ω hp hw
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun b _ =>
    clock_bound S.graph (a ω) (S.P b) _ hL hp.1 hp.2 hu hw hB hℓ hε m

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume
end
