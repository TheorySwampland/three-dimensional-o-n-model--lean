module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.Axis

/-! Sign resampling with a prescribed exterior. The positive-boundary
operator first folds the entire configuration to the upper hemisphere,
keeping the projected environment unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Sign
open scoped Topology InnerProductSpace NNReal

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
  {Λ Ω S : Finset Site} {u : Spin N} {σ τ : SpinConfiguration N}

def factor (u : Spin N) (β : ℝ) (σ : SpinConfiguration N) (b : Assignment Λ) : ℝ :=
  W u β σ (fun i => σ i.val) b

def mass (u : Spin N) (β : ℝ) (Λ : Finset Site) (σ : SpinConfiguration N) : ℝ :=
  ∑ b : Assignment Λ, factor u β σ b

def chance (u : Spin N) (β : ℝ) (σ : SpinConfiguration N) (b : Assignment Λ) : ℝ :=
  factor u β σ b / mass u β Λ σ

def update (u : Spin N) (β : ℝ) (Λ : Finset Site) (F : SpinConfiguration N → ℝ)
    (σ : SpinConfiguration N) : ℝ :=
  ∑ b : Assignment Λ, F (assign u σ b) * chance u β σ b

def plus (u : Spin N) (β : ℝ) (Λ : Finset Site) (F : SpinConfiguration N → ℝ)
    (σ : SpinConfiguration N) : ℝ :=
  update u β Λ F (positive u σ)

theorem factor_pos (u : Spin N) (β : ℝ) (σ : SpinConfiguration N) (b : Assignment Λ) :
    0 < factor u β σ b := W_pos _ _ _ _ _

theorem mass_pos (u : Spin N) (β : ℝ) (Λ : Finset Site) (σ : SpinConfiguration N) :
    0 < mass u β Λ σ := Finset.sum_pos (fun _ _ => factor_pos _ _ _ _) Finset.univ_nonempty

theorem chance_pos (u : Spin N) (β : ℝ) (σ : SpinConfiguration N) (b : Assignment Λ) :
    0 < chance u β σ b := div_pos (factor_pos _ _ _ _) (mass_pos _ _ _ _)

theorem sum_chance (u : Spin N) (β : ℝ) (Λ : Finset Site) (σ : SpinConfiguration N) :
    ∑ b : Assignment Λ, chance u β σ b = 1 := by
  simp only [chance,← Finset.sum_div]
  exact div_self (mass_pos u β Λ σ).ne'

theorem continuous_factor (u : Spin N) (β : ℝ) (b : Assignment Λ) :
    Continuous (fun σ => factor u β σ b) := by
  unfold factor W
  let base (σ : SpinConfiguration N) (x : Site) : SpinSpace N := (σ x).val
  have hc : Continuous base := continuous_pi (continuous_spin N)
  have hh := continuous_weight_param (X := SpinConfiguration N) (N := N) (Λ := Λ)
    (t := fun _ => β) (b := base) (η := fun σ => signs u (fun i => σ i.val) b)
    continuous_const hc (continuous_signs u b)
  simpa only [base] using hh

theorem continuous_mass (u : Spin N) (β : ℝ) (Λ : Finset Site) :
    Continuous (mass u β Λ) :=
  continuous_finsetSum _ fun _ _ => continuous_factor _ _ _

theorem continuous_chance (u : Spin N) (β : ℝ) (b : Assignment Λ) :
    Continuous (fun σ => chance u β σ b) :=
  (continuous_factor u β b).div (continuous_mass u β Λ) (fun _ => (mass_pos _ _ _ _).ne')

theorem continuous_update (u : Spin N) (β : ℝ) (Λ : Finset Site) {F : SpinConfiguration N → ℝ}
    (hc : Continuous F) : Continuous (update u β Λ F) :=
  continuous_finsetSum _ fun b _ => (hc.comp (continuous_assign u b)).mul (continuous_chance u β b)

theorem continuous_plus (u : Spin N) (β : ℝ) (Λ : Finset Site) {F : SpinConfiguration N → ℝ}
    (hc : Continuous F) : Continuous (plus u β Λ F) :=
  (continuous_update u β Λ hc).comp (continuous_positive u)

theorem update_quotient (u : Spin N) (β : ℝ) (Λ : Finset Site) (F : SpinConfiguration N → ℝ)
    (σ : SpinConfiguration N) : update u β Λ F σ =
      (∑ b : Assignment Λ, F (assign u σ b) * factor u β σ b) / mass u β Λ σ := by
  simp only [update,chance,Finset.sum_div,mul_div_assoc]

theorem update_const (u : Spin N) (β : ℝ) (Λ : Finset Site) (σ : SpinConfiguration N) (c : ℝ) :
    update u β Λ (fun _ => c) σ = c := by
  rw [update,← Finset.mul_sum,sum_chance,mul_one]

theorem update_affine (u : Spin N) (β : ℝ) (Λ : Finset Site) (σ : SpinConfiguration N)
    (F G : SpinConfiguration N → ℝ) (c : ℝ) :
    update u β Λ (fun τ => c * F τ + G τ) σ = c * update u β Λ F σ + update u β Λ G σ := by
  simp only [update,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]

theorem update_neg (u : Spin N) (β : ℝ) (Λ : Finset Site) (σ : SpinConfiguration N)
    (F : SpinConfiguration N → ℝ) :
    update u β Λ (fun τ => -F τ) σ = -update u β Λ F σ := by
  simp only [update,neg_mul,Finset.sum_neg_distrib]

theorem update_mono {F G : SpinConfiguration N → ℝ}
    (he : ∀ b : Assignment Λ, F (assign u σ b) ≤ G (assign u σ b)) :
    update u β Λ F σ ≤ update u β Λ G σ :=
  Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (he b) (chance_pos _ _ _ _).le

theorem update_le {F : SpinConfiguration N → ℝ} {c : ℝ}
    (he : ∀ b : Assignment Λ, F (assign u σ b) ≤ c) :
    update u β Λ F σ ≤ c :=
  (update_mono (G := fun _ => c) he).trans_eq (update_const _ _ _ _ _)

theorem le_update {F : SpinConfiguration N → ℝ} {c : ℝ}
    (he : ∀ b : Assignment Λ, c ≤ F (assign u σ b)) :
    c ≤ update u β Λ F σ :=
  (update_const u β Λ σ c).symm.le.trans (update_mono he)

theorem abs_update_le (u : Spin N) (β : ℝ) (Λ : Finset Site) (σ : SpinConfiguration N)
    (F : C(SpinConfiguration N,ℝ)) : |update u β Λ F σ| ≤ ‖F‖ := by
  have h (τ) : |F τ| ≤ ‖F‖ := by simpa only [Real.norm_eq_abs] using F.norm_coe_le_norm τ
  exact abs_le.mpr ⟨le_update fun _ => (abs_le.mp (h _)).1,update_le fun _ => (abs_le.mp (h _)).2⟩

theorem plus_positive (u : Spin N) (β : ℝ) (Λ : Finset Site) (F : SpinConfiguration N → ℝ)
    (σ : SpinConfiguration N) : plus u β Λ F (positive u σ) = plus u β Λ F σ := by
  rw [plus,positive_idem,plus]

theorem plus_assign (u : Spin N) (β : ℝ) (Λ : Finset Site) (F : SpinConfiguration N → ℝ)
    (σ : SpinConfiguration N) (b : Assignment Ω) : plus u β Λ F (assign u σ b) = plus u β Λ F σ := by
  rw [plus,positive_assign,plus]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement
end
