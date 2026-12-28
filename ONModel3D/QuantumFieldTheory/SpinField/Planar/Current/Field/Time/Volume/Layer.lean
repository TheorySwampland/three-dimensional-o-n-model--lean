module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Layer.Iteration

/-! Apply the layer bounds at the initial table. Deterministic
small sets use the same clock estimate as choices made by a
stopping rule. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Layer

open MeasureTheory NonGaussian
open Twist.Row.Retain (Arrival)
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : Arrival}
    {k i t t₀ : ℕ} {M γ κ W C : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {a : Ω → S.I} {p : Ω → S.I → ℝ} {d : Ω → Site → ℝ}

theorem Single.bounded (hs : Single ν S k M γ κ W C t₀) (hb : Bad ν S k γ W t₀)
    (ho : S.o = 0) (hγ : γ ≤ 1) (hκ : 0 < κ) (hW : 0 ≤ W) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hi : i+t = k) (ht : t₀ ≤ t) (h : Dominated S.graph S.q S.a μ a p)
    (hq : 0 ≤ S.q) (hy : row S (window k) ≤ S.row k)
    (hd : ∀ᵐ ω ∂μ, ∀ x ∈ window k, 0 ≤ d ω x ∧ d ω x ≤ 1)
    (hw : ∀ᵐ ω ∂μ, ∑ x ∈ window k, d ω x ≤ W * ((2:ℝ)^k)^3 * ((2:ℝ)^t)^(-γ)) :
    Paid μ (fun ω => future S.graph (window k) S.P (a ω) (p ω) (d ω))
      (total κ C * ((2:ℝ)^t)^(-κ) * M * S.row k) := by
  apply hs.all hb ho hγ hκ hW hC hM hi ht h hd
  have hp := Paid.sum (window k) fun b _ => h.leg hq (S.P b)
  have h₀ : 0 ≤ W * ((2:ℝ)^k)^3 * ((2:ℝ)^t)^(-γ) := by positivity
  exact (hp.scale h₀).mono
    (hw.mono fun ω hω => mul_le_mul_of_nonneg_right hω (entrance_nonneg ..))
    (mul_le_mul_of_nonneg_left hy h₀)

theorem Single.small (hs : Single ν S k M γ κ W C t₀) (hb : Bad ν S k γ W t₀)
    (ho : S.o = 0) (hγ : γ ≤ 1) (hκ : 0 < κ) (hW : 0 ≤ W) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hi : i+t = k) (ht : t₀ ≤ t) (hq : 0 ≤ S.q) (hy : row S (window k) ≤ S.row k)
    {A : Finset Site} (hA : A ⊆ window k)
    (hw : (A.card:ℝ) ≤ W * ((2:ℝ)^k)^3 * ((2:ℝ)^t)^(-γ)) :
    Volume.total S.graph (window k) S.P S.a S.q A ≤
      total κ C * ((2:ℝ)^t)^(-κ) * M * S.row k := by
  let w (x : Site) : ℝ := if x ∈ A then 1 else 0
  have hd (x : Site) : 0 ≤ w x ∧ w x ≤ 1 := by unfold w; split <;> simp
  have hx : ∑ x ∈ window k, w x = (A.card:ℝ) := by
    unfold w
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hA]
    simp
  have hp := hs.bounded hb ho hγ hκ hW hC hM hi ht (initial S.graph hq S.a) hq hy
    (d := fun _ => w) (Filter.Eventually.of_forall fun _ x _ => hd x)
    (Filter.Eventually.of_forall fun _ => hx.trans_le hw)
  apply (ENNReal.ofReal_le_ofReal_iff hp.1).mp
  rw [← future_set S.graph S.P S.a hq hA]
  simpa using hp.bound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Layer
end
