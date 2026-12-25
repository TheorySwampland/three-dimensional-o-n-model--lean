module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Low.Row
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Window.Sign

/-! Lower comparison of ordinary words by a planar choice of signs. The finite-volume
matching weights are nonnegative, so only the bilinear products of directions enter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n : ℕ} {f : Fin n → Fin N → ℝ}

open Selector
open Selector.Circle (skew skew_bounds edgeProd)
open Duration (direction direction_unit)

/-- Compare each factor of an edge product, using the cardinality of the index set as
an upper bound on the number of factors. -/
theorem compare_edgeProd {α : Type} [Fintype α] [LinearOrder α] (σ : Equiv.Perm α)
    {V W : α → α → ℝ} {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hV : ∀ k l, 0 ≤ V k l)
    (hW : ∀ k l, r * V k l ≤ W k l) :
    r ^ Fintype.card α * edgeProd V σ ≤ edgeProd W σ := by
  let s := Finset.univ.filter fun k => k < σ k
  calc
    _ ≤ r ^ s.card * edgeProd V σ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr hr' (Finset.card_le_univ _))
        (Finset.prod_nonneg fun k _ => hV k _)
    _ = ∏ k ∈ s, r * V k (σ k) := by rw [Finset.prod_mul_distrib,Finset.prod_const]; rfl
    _ ≤ _ := Finset.prod_le_prod₀ (fun k _ => mul_nonneg hr (hV k _)) fun k _ => hW k _

/-- Null directions with strictly positive off-diagonal products dominate any signed planar
word, with a constant independent of the sites and of the signs. -/
theorem compare_ordinary (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hf : ∀ l, ∑ a ∈ Finset.univ.erase i, f l a ^ 2 ≤ 1)
    (hpos : ∀ k l, k ≠ l → 0 < skew i (f k) (f l)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : Fin n → Bool) (x : Fin n → Site) (s : Finset (Fin n)) (R : ℕ),
      C * Circle.word i j ν R (direction j ∘ c) x s ∅ ≤ Circle.word i j ν R f x s ∅ := by
  obtain ⟨d,hd,hd'⟩ := exists_lower (fun z : Fin n × Fin n => skew i (f z.1) (f z.2))
    (fun z => z.1 ≠ z.2) fun z hz => hpos _ _ hz
  let r := min 1 (d / 2)
  have hr : 0 < r := by positivity
  refine ⟨r ^ Fintype.card (Fin n ×ₗ Bool),by positivity,fun c x s R => ?_⟩
  have hdir (k l : Fin n) := skew_bounds (direction_unit hij (c k)).le (direction_unit hij (c l)).le
  have he (k l : Fin n) :
      r * (skew i (direction j (c k)) (direction j (c l)) / 2) ≤ skew i (f k) (f l) / 2 := by
    by_cases hk : k = l
    · subst l
      have h0 := Circle.skew_self (f := direction j ∘ c) (v := k) (direction_unit hij (c k))
      rw [show skew i (direction j (c k)) (direction j (c k)) = 0 from h0,zero_div,mul_zero]
      exact div_nonneg (skew_bounds (hf k) (hf k)).1 zero_le_two
    · have h1 : r ≤ d / 2 := min_le_right _ _
      have h2 : d ≤ skew i (f k) (f l) := hd' (k,l) hk
      have h3 := (hdir k l).2
      nlinarith
  rw [Circle.word,Circle.word,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by simp; positivity)
  refine le_of_tendsto_of_tendsto ((Circle.tendsto_pack h hij (direction j ∘ c) x s ∅).const_mul _)
    (Circle.tendsto_pack h hij f x s ∅) (.of_forall fun m => ?_)
  simp only [Circle.tour_pack,Circle.pack,Circle.wire,← mul_div_assoc,Finset.mul_sum,Function.comp_apply]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ hσ => ?_) ENNReal.toReal_nonneg
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right
    (compare_edgeProd σ hr.le (min_le_left _ _) (fun k l => div_nonneg (hdir _ _).1 zero_le_two)
      (fun k l => he _ _)) ?_
  exact ((Circle.wick_bound hij (Circle.strength h m)
    (fun p : Fin n ×ₗ Bool => dyadicProjection m (x (ofLex p).1)) (Circle.seats s ∅)
      (q := 1) (fun _ => one_pos) le_rfl).1 σ hσ).1

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
