module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Price.Tail
import Mathlib.Tactic

/-! One uniform price bound for a forced pair. A repeated endpoint pays the
same absolute factor. There is no dependence on the graph size or record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Price

open MeasureTheory Noise

variable {T Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {S R : Finset T}
  {Y : Ω → T → ℝ} {B G D F : Ω → ℝ} {d : T → Ω → ℝ} {C L p h t : ℝ}

variable [Fintype T]

open Chance (source both selected)
variable [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω]
  [IsProbabilityMeasure ν]

variable {b g e : (T → Bool) → Ω → ℝ}

open Finset
variable [DecidableEq T]

open Moderate (coin)

theorem forced (ω : T → Bool) (i j : T) :
    selected ω ⊆ selected (both ω i j) ∧ (selected (both ω i j) \ selected ω).card ≤ 2 ∧
      i ∈ selected (both ω i j) ∧ j ∈ selected (both ω i j) := by
  rw [Chance.selected_both]
  refine ⟨fun k hk => mem_insert_of_mem (mem_insert_of_mem hk), ?_, by simp, by simp⟩
  have h : insert j (insert i (selected ω)) \ selected ω ⊆ {j,i} := by
    intro k hk
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hk
    simpa [h₂] using h₁
  exact (card_le_card h).trans ((card_insert_le _ _).trans (by simp))

theorem Input.forced_le (a : Input ν Y h B G D d)
    (hb : Refines ν Y B b) (hg : Refines ν Y G g) (he : Refines ν Y D e)
    (hh : 0 < h) (ht : 0 < t) (hL : 8 ≤ L) (ω : T → Bool) (i j : T) :
    (if ω i = false ∧ ω j = false then price ν Y h t B d (both ω i j) i j else 0) ≤
      factor * (∫ σ, J t (b ω σ) (target t L (g ω) (e ω) σ) ∂ν) +
        ∫ x, weighted univ ν Y t (offset h t L G D d (both ω i j)) (atFull i) (atFull j) x := by
  split
  · next hv =>
      obtain ⟨hs,hc,hi,hj⟩ := forced ω i j
      have h₁ : i ∉ selected ω := by simp [hv.1]
      have h₂ : j ∉ selected ω := by simp [hv.2]
      rw [price, dite_eq_left (And.intro hi hj)]
      exact (a.split_le hh ht hL _ _ _ _).trans
        (add_le_add (a.main_le hb hg he ht hL ω hs hc ⟨i,hi⟩ ⟨j,hj⟩ h₁ h₂) le_rfl)
  refine add_nonneg (mul_nonneg factor_pos.le (integral_nonneg (fun σ =>
    J_nonneg ht (hb.pos ω σ) (target_nonneg ht hL (hg.pos ω) (he.pos ω) σ)))) ?_
  exact integral_nonneg fun x => div_nonneg
    (mul_nonneg (mark_pos _ _ _).le (le_max_right _ _)) ht.le

theorem bound : ∃ C : ℝ, 0 < C ∧
    ∀ {T Ω : Type} [Fintype T] [DecidableEq T] [TopologicalSpace Ω] [CompactSpace Ω]
      [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
      {Y : Ω → T → ℝ} {p h t L : ℝ} {B G D : Ω → ℝ} {d : T → Ω → ℝ}
      {b g e : (T → Bool) → Ω → ℝ},
      0 < p → p ≤ 1/2 → 0 < h → h = p*t → 8 ≤ L →
      Input ν Y h B G D d → Refines ν Y B b → Refines ν Y G g → Refines ν Y D e →
      ∀ i j : T,
      (∑ ω, Moderate.coin p ω * (if ω i = false ∧ ω j = false then
        price ν Y h t B d (both ω i j) i j else 0)) ≤
        C * ((∑ ω, Moderate.coin p ω * ∫ σ, J t (b ω σ) (target t L (g ω) (e ω) σ) ∂ν) +
          Real.exp (-L/2) * ∫ σ, D σ ∂ν) := by
  refine ⟨factor,factor_pos,?_⟩
  intro T Ω _ _ _ _ _ _ ν _ Y p h t L B G D d b g e hp hp' hh ht hL a hb hg he i j
  have ht' := pos_of_mul_pos_right (hh.trans_eq ht) hp.le
  have h₀ (ω : T → Bool) := Moderate.Variance.coin_nonneg hp.le
    (show p ≤ 1 by linarith only [hp']) ω
  refine (sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left
    (a.forced_le hb hg he hh ht' hL ω i j) (h₀ ω))).trans ?_
  simp only [mul_add (coin p _),sum_add_distrib,mul_left_comm (coin p _) factor,
    ← Finset.mul_sum]
  rw [mul_add]
  exact add_le_add le_rfl (a.weighted_average hp hp' hh ht hL i j)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Price
end
