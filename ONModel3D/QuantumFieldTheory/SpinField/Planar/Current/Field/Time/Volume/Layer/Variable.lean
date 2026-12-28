module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Layer

/-! Normalize a stopped choice by its common weight cap. Sound
points keep the original volume quota, and the rest are charged
by the dyadic layer estimate for damaged points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Layer

open MeasureTheory NonGaussian
open Twist.Row.Retain (Arrival)
open Bridge.Chain.Adaptive (axisStep)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : Arrival}
    {k i t t₀ : ℕ} {M γ κ W C n U A : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {a : Ω → S.I} {p : Ω → S.I → ℝ} {d : Ω → Site → ℝ}

private theorem rescale {D : Finset Site} (hu : 0 < U)
    (h : Paid μ (fun ω => future S.graph D S.P (a ω) (p ω) (fun x => d ω x / U)) A) :
    Paid μ (fun ω => future S.graph D S.P (a ω) (p ω) (d ω)) (U*A) := by
  refine (h.scale hu.le).mono (Filter.Eventually.of_forall fun ω => ?_) le_rfl
  unfold future
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ => by rw [← mul_assoc,mul_div_cancel₀ _ hu.ne']

theorem Single.variable_choice (hs : Single ν S k M γ κ W C t₀) (hb : Bad ν S k γ W t₀)
    (ho : S.o = 0) (hγ : γ ≤ 1) (hκ : 0 < κ) (hW : 0 ≤ W) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hi : i+t = k) (ht : t₀ ≤ t) (h : Dominated S.graph S.q S.a μ a p) (hu : 0 < U)
    (hd : ∀ᵐ ω ∂μ, ∀ x ∈ window k, 0 ≤ d ω x ∧ d ω x ≤ U)
    (hw : ∀ᵐ ω ∂μ, ∑ x ∈ window k, d ω x ≤ U * n)
    (hgood : ∀ e : Ω → Site → ℝ,
      (∀ᵐ ω ∂μ, ∀ x ∈ window k, 0 ≤ e ω x ∧ e ω x ≤ 1) →
      (∀ᵐ ω ∂μ, ∑ x ∈ window k, e ω x ≤ n) →
      (∀ᵐ ω ∂μ, Pads ν S k i (window k) (p ω) (e ω) (fun x => x + axisStep i)) →
      Paid μ (fun ω => future S.graph (window k) S.P (a ω) (p ω) (e ω)) (A * S.row k)) :
    Paid μ (fun ω => future S.graph (window k) S.P (a ω) (p ω) (d ω))
      (U * (A + total κ C * ((2:ℝ)^t)^(-κ) * M) * S.row k) := by
  let w (ω : Ω) (x : Site) := d ω x / U
  let e (ω : Ω) := sound ν S i (p ω) (w ω)
  have hw' : ∀ᵐ ω ∂μ, ∀ x ∈ window k, 0 ≤ w ω x ∧ w ω x ≤ 1 :=
    hd.mono fun _ hω x hx =>
      ⟨div_nonneg (hω x hx).1 hu.le,(div_le_one hu).mpr (hω x hx).2⟩
  have he : ∀ᵐ ω ∂μ, ∀ x ∈ window k, 0 ≤ e ω x ∧ e ω x ≤ w ω x :=
    hw'.mono fun ω hω x hx => sound_le ν S i (p ω) (hω x hx).1
  have hn : ∀ᵐ ω ∂μ, ∑ x ∈ window k, e ω x ≤ n := by
    filter_upwards [he,hw] with ω h₀ h₁
    refine (Finset.sum_le_sum (fun x hx => (h₀ x hx).2)).trans ?_
    unfold w
    rw [← Finset.sum_div,div_le_iff₀ hu,mul_comm]
    exact h₁
  have hl := hgood e ((he.and hw').mono fun _ hω x hx =>
    ⟨(hω.1 x hx).1,(hω.1 x hx).2.trans (hω.2 x hx).2⟩) hn
    (Filter.Eventually.of_forall fun _ => sound_pads ho (by omega) _ _)
  have hr := hs.bad hb ho hγ hκ hW hC hM hi ht h
  rw [mul_assoc,add_mul]
  exact rescale (S := S) hu (h.split (hw'.mono fun _ hω x hx => (hω x hx).2) hl hr le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Layer
end
