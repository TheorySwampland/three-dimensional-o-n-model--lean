module

public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Density.Bad
public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Route.Initial
import Mathlib.Tactic

/-! Pay for the initial field bound with a single path to a diagonal
anchor. Taking a union over the endpoints of the large cube supplies
the cutoff required by the depletion estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Density

open Filter MeasureTheory Finset Typical
open Cylinder.Sign (axis diagonal gap)

theorem finite_union {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {s : Finset ι} {E : ι → Set Ω} {a : ℝ} (h : ∀ i ∈ s, μ.real (E i) ≤ a) :
    μ.real (⋃ i ∈ s, E i) ≤ s.card * a := by
  refine (measureReal_biUnion_finset_le _ _).trans ((sum_le_sum h).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul]

def RadiusTail {N : ℕ+} {T : Type} [Fintype T] (μ : Measure (T → Spin N)) (C : ℝ) : Prop :=
  ∀ (S : Finset T) (t : ℝ),
    μ.real {σ | Sign.weight |axis σ| S < Real.exp (-t)} ≤ Real.exp (C * S.card - t/4)

variable {β a C : ℝ} {N : ℕ+}

theorem failure (hβ : 0 < β) (ha : 0 < a) (hC : 0 < C) :
    ∃ W > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] (p : Site →+ T)
        (h : ℝ), 0 < h → h ≤ 1 → ∀ (μ : Measure (T → Spin N)) [IsFiniteMeasure μ],
      RadiusTail μ C → ∀ (τ ε A D : ℝ) (j : T),
      μ.real {σ | diagonal β p h n j σ < a * (n:ℝ)^3} ≤ A →
      μ.real {σ | Real.exp (-W*n) ≤ Sign.field β p h σ j ∧
        ε * (n:ℝ)^7 < gap β p h τ n j j σ} ≤ D →
      μ.real {σ | ¬ Block β p h a W τ ε n j σ} ≤ A + D + (n:ℝ)^3 * Real.exp (-(64*n)) := by
  let G := 4*(3*C + 64)
  obtain ⟨W,hW,hw⟩ := Route.initial hβ (by unfold G; positivity : 0 < G) ha
  refine ⟨W,hW,?_⟩
  filter_upwards [hw] with n hn T _ _ _ p h hh hu μ _ ht τ ε A D j h₁ h₂
  let E := {σ : T → Spin N | diagonal β p h n j σ < a * (n:ℝ)^3}
  let F := {σ : T → Spin N | Real.exp (-W*n) ≤ Sign.field β p h σ j ∧
    ε * (n:ℝ)^7 < gap β p h τ n j j σ}
  let S (v : Site) := (Spread.path 0 0 v).image (fun u => j+p u)
  let R (v : Site) := {σ : T → Spin N | Sign.weight |axis σ| (S v) < Real.exp (-(G*n))}
  have h₃ : μ.real (⋃ v ∈ cube n, R v) ≤ (n:ℝ)^3 * Real.exp (-(64*n)) := by
    rw [← Nat.cast_pow,← cube_card]
    refine finite_union fun v hv => (ht (S v) (G*n)).trans (Real.exp_le_exp.mpr ?_)
    have hc : ((S v).card : ℝ) ≤ 3*n := by
      exact_mod_cast card_image_le.trans (Spread.path_card 0 0 hv)
    unfold G
    linarith only [mul_le_mul_of_nonneg_left hc hC.le]
  refine (measureReal_mono (s₂ := E ∪ F ∪ ⋃ v ∈ cube n, R v) ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add
      ((measureReal_union_le _ _).trans (add_le_add h₁ h₂)) h₃))
  intro σ hσ
  by_contra hx
  obtain ⟨h₄,h₅⟩ := not_or.mp (show ¬ ((σ ∈ E ∨ σ ∈ F) ∨ σ ∈ ⋃ v ∈ cube n, R v) from hx)
  have hd : a * (n:ℝ)^3 ≤ diagonal β p h n j σ := not_lt.mp (not_or.mp h₄).1
  have hm : Real.exp (-W*n) ≤ Sign.field β p h σ j := by
    have hdiag : a * (n:ℝ)^3 ≤ ∑ u ∈ cube n, Sign.M (Sign.interaction β p)
        (fun _ => h) |axis σ| (j+p u) (j+p u) := by
      rw [Sign.M_abs]
      exact hd
    have h6 := hn p h hh hu j (abs_nonneg _) (axis_bound σ) hdiag
      (fun v hv => not_lt.mp fun he => h₅ (Set.mem_iUnion₂.mpr ⟨v,hv,he⟩))
    rw [Sign.m_abs] at h6
    exact h6
  exact hσ ⟨hd,hm,not_lt.mp fun h => (not_or.mp h₄).2 ⟨hm,h⟩⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Density
end
