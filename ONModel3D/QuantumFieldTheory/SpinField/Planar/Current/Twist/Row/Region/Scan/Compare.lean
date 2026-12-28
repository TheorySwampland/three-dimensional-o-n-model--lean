module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Scan.Run
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Sparse.Labels.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production.Periodic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Charge

/-! At any fixed separation the two ordinary histories in the
terminal window force a uniform comparison of the charge ratios.
The excluded boundary width may depend on this separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Scan

open Filter NonGaussian StatisticalMechanics.PhaseDiagram
open NonGaussian.Qualification (amplitude)
open Charge (Regular)
open Scaling.Thermal.Length
open Marked (Wide)
open Weak.Lower (portion portion_pos)
open Critical (slidingConstant)
open Sparse (critical wide_of_lower LabelsAt)

variable {l : ℕ} {δ η C a α H ρ A : ℝ} {S : Run l δ η C}

def Agreement (S : Run l δ η C) (a α H ρ A : ℝ) : Prop :=
  ∀ d : ℕ, 10 ≤ d → ∃ L : ℕ, ∀ᶠ r : ℕ in atTop,
    ∀ i j : ℕ, i+d=j → L ≤ i → j+L ≤ S.last r → S.last r-S.size a r ≤ j →
      Regular (X betaChi) (1+α) H (2^i) →
      Regular (X betaChi) (1+α) H (2^j) → Wide α ρ A critical i j

theorem compare (S : Run l δ η C) (hl : 4 ≤ l) (hδ : 0 < δ) (hη : δ ≤ η)
    (hC : 1 ≤ C) (ha : 0 < a) (ha' : a ≤ 1) (hgap : 12*a ≤ δ)
    (hα : 0 < α) (hα' : α < 1/8) (hH : 0 < H)
    (hρ : 3-α < ρ) (hr : ρ < 3) :
    ∃ A ≥ (1:ℝ), Agreement S a α H ρ A := by
  obtain ⟨F,hF,hist⟩ := Marked.Transfer.uniform hα (by linarith only [hα']) hρ hr hH
  have hp : LabelsAt ρ F := LabelsAt.of_periodic fun _ hξ =>
    Label.Production.periodic (by linarith only [hρ,hα']) hr hF hξ
  obtain ⟨B,hB,hB'⟩ := Weak.Lower.exists_ratio
  have hh := portion_pos (show 1 ≤ B by omega)
  let ξ := (portion B/8) / (127:ℝ)^3
  have hξ : 0 < ξ := by unfold ξ; positivity
  have hu : ξ * (127:ℝ)^3 ≤ portion B/8 := (div_mul_cancel₀ _ (by positivity)).le
  obtain ⟨ε,hε,hp'⟩ := hp ξ hξ
  obtain ⟨c,hc,T,_,hi⟩ := Remote.inner_of_regular hH
  obtain ⟨L₀,hL₀,he⟩ := Remote.enlargement hc
  obtain ⟨L,⟨K,hK,hk⟩,hL,hl'⟩ :=
    (hp'.and ((eventually_ge_atTop L₀).and (eventually_gt_atTop l))).exists
  obtain ⟨D,m,hm⟩ := Region.Interval.joint hl hδ hη hC hgap
    (hL₀.trans hL) hl' hB hB' hc (he L hL critical) hξ hu K hK
  refine ⟨max (max H F) ε⁻¹,hF.trans ((le_max_right ..).trans (le_max_left ..)),?_⟩
  intro d hd
  refine ⟨max T (max L (m d)),?_⟩
  filter_upwards [S.grows.eventually_ge_atTop D] with r hD i j hij h₀ h₁ h₂ h₃ h₄
  have h₅ := (S.record r).le
  have h₆ := hm (S.first r) (S.last r) (by omega) (S.initial r) (S.record r)
  have h₇ : ((S.last r-j:ℕ):ℝ) ≤ a*((S.last r-S.first r:ℕ):ℝ) :=
    (Nat.cast_le.mpr (show S.last r-j ≤ S.size a r by omega)).trans (Nat.floor_le (by positivity))
  have h₈ := (S.room ha.le ha' r).trans h₂
  have hj := hi critical (2^j) ((show T ≤ j by omega).trans (Nat.lt_two_pow_self (n := j)).le)
    (Delay.linear_history (by linarith only [hα]) hH h₄)
  have ht : L*2^j ≤ 2^(S.last r) := by
    refine (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := L)).le).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hx := hist critical i h₃
  have hy := hist critical j h₄
  refine wide_of_lower hε (by omega) h₃ h₄ hx hy (le_of_not_ge ?_)
  intro hn
  have hz := hk d i j (2^(S.last r)) l B hd hij hl hl' ht hx hy hn
  obtain ⟨_,⟨_,hn'⟩,hyes⟩ := (h₆.and_eventually hz).exists
  exact hn' d j h₈ (by omega) h₇ hj hyes

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Scan
end
