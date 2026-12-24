module

public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Climb
public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Rare
public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Cover
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The weighted average of a function over a tile changes little when the function is
read at the representatives, for a single environment, continuity/strip-tail.md (3)
and continuity/variable.md (6). Sites near a large weight are counted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip

open Color
open Mark (Axes)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Classical

variable {N : ℕ+} {β C t T M : ℝ} {E : Axes N} {n : ℕ} {η : SpinConfiguration N}

theorem tile_change_le (hβ : 0 ≤ β) (hC : 0 ≤ C) (ht : 0 < t) (hT : 0 ≤ T) (hM : 0 ≤ M)
    (h1 : ∀ (u : Site → ℝ) (i : Site) (k : Fin 3), (height β 0 (amplitude E.p η) i ^ 2 +
      height β 0 (amplitude E.q η) i ^ 2) * (u i - u (Span.agent β E n (i, k) η)) ^ 2 ≤
        C * Span.cost β E n i η * Span.energyAt β E n i u η)
    (h2 : ∀ (u : Site → ℝ) (i : Site), ∀ e ∈ Span.near i, ∀ f ∈ Span.near i,
      (u (Span.agent β E n e η) - u (Span.agent β E n f η)) ^ 2 ≤
        C * Span.cost β E n i η * Span.energyAt β E n i u η)
    (h3 : ∀ (u : Site → ℝ) (i : Site), 0 ≤ Span.energyAt β E n i u η)
    {R b : ℕ} (hR : 1 ≤ R) (hb : 1 ≤ b) {P U : Finset Site} (hP : (P.card : ℝ) ≤ (R:ℝ) ^ 3)
    (hU : ∀ x ∈ P, move x (box b) ⊆ U) {π : Site → Site} (hπ : ∀ x ∈ P, π x ∈ move x (box b))
    (hh : ∀ x ∈ P, t ≤ height β 0 (amplitude E.p η) (π x)) {u : Site → ℝ}
    (hu : ∀ x ∈ P, |u x| ≤ M ∧ |u (π x)| ≤ M) :
    ((∑ x ∈ P, height β 0 (amplitude E.p η) x * (u x - u (π x))) / (R:ℝ) ^ 3) ^ 2 ≤
      2 * (3 * C * (20 + t⁻¹ ^ 2)) * (b * T * (2 * b + 1) ^ 3 / (R:ℝ) ^ 3) *
          ∑ z ∈ U, Span.energyAt β E n z u η +
        8 * M ^ 2 * (2 * b + 1) ^ 6 / (R:ℝ) ^ 6 * crowd β E n T U η ^ 2 := by
  let K := 3 * C * (20 + t⁻¹ ^ 2)
  have hK : 0 ≤ K := by positivity
  have hb1 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hR3 : (0:ℝ) < (R:ℝ) ^ 3 := by positivity
  let f (x : Site) := height β 0 (amplitude E.p η) x * (u x - u (π x))
  let e (z : Site) := Span.energyAt β E n z u η
  have he (z) : 0 ≤ e z := h3 u z
  have hD (i) : 0 ≤ Span.cost β E n i η := zero_le_one.trans (Span.one_le_cost hβ E n i η)
  let G (x : Site) : Prop := ∀ z ∈ move x (box b), Span.cost β E n z η ≤ T
  let P₁ := P.filter G
  let P₂ := P.filter fun x => ¬ G x
  have hsplit : ∑ x ∈ P, f x = ∑ x ∈ P₁, f x + ∑ x ∈ P₂, f x :=
    (Finset.sum_filter_add_sum_filter_not P G f).symm
  -- the sites without large weights nearby
  have g1 (x) (hx : x ∈ P₁) : f x ^ 2 ≤ K * b * T * ∑ z ∈ move x (box b), e z := by
    obtain ⟨hxP, hxG⟩ := Finset.mem_filter.mp hx
    refine (climb_sq_le hβ hC ht h1 h2 h3 hb (hπ x hxP) (hh x hxP) u).trans ?_
    have a1 : 3 * C * (2 + t⁻¹ ^ 2 + 18 * b) ≤ K * b := by
      have a2 : 2 + t⁻¹ ^ 2 + 18 * (b:ℝ) ≤ (20 + t⁻¹ ^ 2) * b := by
        have := le_mul_of_one_le_right (by positivity : 0 ≤ t⁻¹ ^ 2) hb1
        linarith
      calc 3 * C * (2 + t⁻¹ ^ 2 + 18 * b) ≤ 3 * C * ((20 + t⁻¹ ^ 2) * b) := by gcongr
        _ = K * b := by ring
    have a3 : ∑ z ∈ move x (box b), Span.cost β E n z η * Span.energyAt β E n z u η ≤
        T * ∑ z ∈ move x (box b), e z := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_right (hxG z hz) (he z)
    have a4 : 0 ≤ ∑ z ∈ move x (box b), Span.cost β E n z η * Span.energyAt β E n z u η :=
      Finset.sum_nonneg fun z _ => mul_nonneg (hD z) (he z)
    refine (mul_le_mul a1 a3 a4 (by positivity)).trans_eq (by ring)
  have g2 : (∑ x ∈ P₁, f x) ^ 2 ≤ (R:ℝ) ^ 3 * (K * b * T * ((2 * b + 1) ^ 3 * ∑ z ∈ U, e z)) := by
    have hc : (P₁.card : ℝ) ≤ (R:ℝ) ^ 3 :=
      le_trans (by exact_mod_cast Finset.card_filter_le _ _) hP
    refine sq_sum_le_card_mul_sum_sq.trans (mul_le_mul hc ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hR3.le)
    refine (Finset.sum_le_sum g1).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact sum_cover_le P₁ (fun x => move x (box b)) (fun x hx => hU x (Finset.mem_filter.mp hx).1) he
      fun z I₀ hI => ball_count I₀ b z hI
  -- the other sites
  have g3 : |∑ x ∈ P₂, f x| ≤ 2 * M * ((2 * b + 1) ^ 3 * crowd β E n T U η) := by
    have a1 (x) (hx : x ∈ P₂) : |f x| ≤ 2 * M := by
      have hxP := (Finset.mem_filter.mp hx).1
      have h4 := height_mem hβ E η x
      rw [abs_mul, abs_of_nonneg h4.1]
      refine (mul_le_of_le_one_left (abs_nonneg _) h4.2).trans ((abs_sub _ _).trans ?_)
      linarith [(hu x hxP).1, (hu x hxP).2]
    have a2 : (P₂.card : ℝ) ≤ (2 * b + 1) ^ 3 * crowd β E n T U η := by
      let H := U.filter fun z => T < Span.cost β E n z η
      have a3 : P₂ ⊆ H.biUnion fun z => move z (box b) := fun x hx => by
        obtain ⟨hxP, hxG⟩ := Finset.mem_filter.mp hx
        simp only [G, not_forall, not_le] at hxG
        obtain ⟨z, hz, hzT⟩ := hxG
        refine Finset.mem_biUnion.mpr ⟨z, Finset.mem_filter.mpr ⟨hU x hxP hz, hzT⟩, ?_⟩
        rw [Scalar.mem_cell_iff] at hz ⊢
        rwa [dist_comm]
      have a4 : P₂.card ≤ H.card * (2 * b + 1) ^ 3 := by
        refine (Finset.card_le_card a3).trans (Finset.card_biUnion_le_card_mul _ _ _ fun z _ => ?_)
        rw [show (move z (box b)).card = (box b).card from Finset.card_map _, Pressure.box_card]
      have a5 : crowd β E n T U η = H.card := by
        rw [crowd, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [a5, mul_comm]
      exact_mod_cast a4
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ a1).trans ?_)
    rw [nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left a2 (by positivity)
  have g4 := sq_le_sq' (by linarith [(abs_le.mp g3).1]) (abs_le.mp g3).2
  rw [div_pow, div_le_iff₀ (by positivity)]
  change (∑ x ∈ P, f x) ^ 2 ≤ _
  rw [hsplit]
  have g5 : (∑ x ∈ P₁, f x + ∑ x ∈ P₂, f x) ^ 2 ≤ 2 * (∑ x ∈ P₁, f x) ^ 2 + 2 * (∑ x ∈ P₂, f x) ^ 2 := by
    nlinarith [sq_nonneg (∑ x ∈ P₁, f x - ∑ x ∈ P₂, f x)]
  refine g5.trans ((add_le_add (mul_le_mul_of_nonneg_left g2 zero_le_two)
    (mul_le_mul_of_nonneg_left g4 zero_le_two)).trans_eq ?_)
  change _ = (2 * K * (b * T * (2 * b + 1) ^ 3 / (R:ℝ) ^ 3) * ∑ z ∈ U, e z + _) * _
  field_simp
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end
