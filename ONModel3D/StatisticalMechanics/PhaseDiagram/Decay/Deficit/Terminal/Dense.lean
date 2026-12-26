module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Low.Point

/-! A normalized density costs at most sixteen in the comparison with the
unnormalized screened expectation. The weight may depend on the present record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset MeasureTheory Report Deficit.Subspace Table.Partition

variable {N : ℕ+} {S : Finset Site} {K l n : ℕ} {P : Protocol ↥S K}
  {q : ↥S → SpinConfiguration N → ℝ} {μ : Measure (SpinConfiguration N)}
  {ξ : Record K} {ζ : Record K → SpinConfiguration N → ℝ}
  {h : SpinConfiguration N → ℝ} (hd : Density P q μ l ξ ζ h)

include hd

theorem dense_weight : Weight (fun _ : Record K => h) :=
  ⟨fun _ => hd.measurable,fun _ σ => (hd.range σ).1,fun _ σ => (hd.range σ).2⟩

theorem dense_pos : 0 < after P q μ l ξ h := (by norm_num : (0:ℝ) < 1/8).trans_le hd.mass

theorem dense_one : denseMean P q μ l ξ h (fun _ => 1) = 1 := by
  simp only [denseMean,mul_one,div_self (dense_pos hd).ne']

omit hd in
theorem dense_zero [IsProbabilityMeasure μ] (hq : Regular q μ) :
    denseMean P q μ l ξ h (fun _ => 0) = 0 := by
  simp only [denseMean,mul_zero,P.cond_const hq,zero_div]

omit hd in
theorem dense_smul (c : ℝ) (F : SpinConfiguration N → ℝ) :
    denseMean P q μ l ξ h (fun σ => c*F σ) = c * denseMean P q μ l ξ h F := by
  unfold denseMean
  simp_rw [mul_left_comm _ c]
  rw [P.cond_smul,mul_div_assoc]

variable [IsProbabilityMeasure μ]

theorem dense_sum (hq : Regular q μ) {I : Type} (s : Finset I)
    {F : I → SpinConfiguration N → ℝ} (hF : ∀ i, Tame (F i)) :
    denseMean P q μ l ξ h (fun σ => ∑ i ∈ s, F i σ) =
      ∑ i ∈ s, denseMean P q μ l ξ h (F i) := by
  change passing P q μ l ξ (fun _ => h) _ / _ = _
  rw [passing_sum hq (dense_weight hd) s hF,sum_div]
  rfl

theorem dense_linear (hq : Regular q μ)
    {V : Type} {Q : V → SpinConfiguration N → ℝ}
    (hQ : ∀ v, AEStronglyMeasurable (Q v) μ) (hB : ∀ v σ, |Q v σ| ≤ 1) :
    LinearOn (denseMean P q μ l ξ h) Q :=
  linearOn_kept hq hQ hB (G := fun _ => h) (fun η =>
    ((dense_weight hd).tame_test η).integrable) l ξ


variable {F H : SpinConfiguration N → ℝ}

omit [IsProbabilityMeasure μ] in
theorem dense_const (c : ℝ) : denseMean P q μ l ξ h (fun _ => c) = c := by
  simpa only [dense_one hd,mul_one] using
    (dense_smul (P := P) (q := q) (μ := μ) (l := l) (ξ := ξ) (h := h) c (fun _ => 1))

theorem dense_mono (hq : Regular q μ) (hF : Tame F) (hH : Tame H) (hFH : ∀ σ, F σ ≤ H σ) :
    denseMean P q μ l ξ h F ≤ denseMean P q μ l ξ h H := by
  exact div_le_div_of_nonneg_right (P.cond_mono hq
    (fun η => (((dense_weight hd).tame_test η).mul hF).integrable)
    (fun η => (((dense_weight hd).tame_test η).mul hH).integrable)
    (fun _ σ => mul_le_mul_of_nonneg_left (hFH _) (hd.range σ).1)) (dense_pos hd).le

theorem dense_add (hq : Regular q μ) (hF : Tame F) (hH : Tame H) :
    denseMean P q μ l ξ h (fun σ => F σ + H σ) =
      denseMean P q μ l ξ h F + denseMean P q μ l ξ h H := by
  simp only [denseMean,mul_add]
  rw [P.cond_add hq (fun η => (((dense_weight hd).tame_test η).mul hF).integrable)
    (fun η => (((dense_weight hd).tame_test η).mul hH).integrable),add_div]

theorem dense_sub (hq : Regular q μ) (hF : Tame F) (hH : Tame H) :
    denseMean P q μ l ξ h (fun σ => F σ - H σ) =
      denseMean P q μ l ξ h F - denseMean P q μ l ξ h H := by
  simp only [denseMean,mul_sub]
  rw [P.cond_sub hq (fun η => (((dense_weight hd).tame_test η).mul hF).integrable)
    (fun η => (((dense_weight hd).tame_test η).mul hH).integrable),sub_div]

theorem dense_jensen (hq : Regular q μ) (hF : Tame F) (n : ℕ) :
    |denseMean P q μ l ξ h F| ^ (2*n) ≤ denseMean P q μ l ξ h (fun σ => F σ ^ (2*n)) := by
  rw [(even_two_mul n).pow_abs]
  cases n with
  | zero => simp only [mul_zero,pow_zero,dense_one hd,le_refl]
  | succ n =>
    let a := denseMean P q μ l ξ h F
    let d := 2*((n:ℝ)+1)*a^(2*n+1)
    let t := a^(2*(n+1))
    have h₁ := dense_mono hd hq (Screen.tame_add (Screen.tame_const t)
      ((Screen.tame_const d).mul (Screen.tame_sub_const hF a))) (Screen.tame_pow hF (2*(n+1)))
      (fun σ => Screen.tangent (F σ) a n)
    rw [dense_add hd hq (Screen.tame_const _) ((Screen.tame_const _).mul
      (Screen.tame_sub_const hF _)),dense_const hd,dense_smul,
      dense_sub hd hq hF (Screen.tame_const _),dense_const hd] at h₁
    simpa only [a,t,sub_self,mul_zero,add_zero] using h₁

theorem dense_compare (hq : Regular q μ) (hF : Tame F) (hf : ∀ σ, 0 ≤ F σ) :
    denseMean P q μ l ξ h F ≤ 16 * passing P q μ l ξ ζ F := by
  have h₁ := hd.below F hF hf
  have h₂ : 0 ≤ passing P q μ l ξ ζ F := by
    have h₀ := P.cond_nonneg (k := l) (ξ := ξ) (Φ := fun _ σ => h σ * F σ)
      hq (fun _ σ => mul_nonneg (hd.range σ).1 (hf σ))
    unfold passing
    linarith
  rw [denseMean,div_le_iff₀ (dense_pos hd)]
  exact h₁.trans ((show 2 * passing P q μ l ξ ζ F =
      16 * passing P q μ l ξ ζ F * (1/8) by ring).trans_le
    (mul_le_mul_of_nonneg_left hd.mass (by positivity)))


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
