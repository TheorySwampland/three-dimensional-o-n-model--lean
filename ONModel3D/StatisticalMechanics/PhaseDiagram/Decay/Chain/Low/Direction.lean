module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Low.Ratio
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Low.Uniform
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Window.Density

/-! The matching expansion at fixed order. Directions in the unit ball with unit
directions on the double labels are dominated by a fixed set of distinct unit directions.
The matching weights need only be nonnegative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n : ℕ} {f g : Fin n → Fin N → ℝ} {D : Finset (Fin n)}

open Selector
open Selector.Circle (skew skew_self skew_bounds matchings mem_matchings edgeProd seats)

/-- The ordinary directions lie in the unit ball, and double labels have unit direction. -/
def Admissible (i : Fin N) (f : Fin n → Fin N → ℝ) (D : Finset (Fin n)) : Prop :=
  (∀ k, ∑ a ∈ Finset.univ.erase i, f k a ^ 2 ≤ 1) ∧
    ∀ k ∈ D, ∑ a ∈ Finset.univ.erase i, f k a ^ 2 = 1

/-- Compare one matching. A pair at one site must be at a double label, where the
bilinear product is zero. -/
theorem compare_matching {σ : Equiv.Perm (Fin n ×ₗ Bool)}
    (hσ : σ ∈ matchings (seats Finset.univ D)) (hf : Admissible i f D)
    (hg : ∀ k, ∑ a ∈ Finset.univ.erase i, g k a ^ 2 ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hpos : ∀ k l, k ≠ l → r ≤ skew i (g k) (g l) / 2) :
    r ^ Fintype.card (Fin n ×ₗ Bool) *
      edgeProd (fun p q => skew i (f (ofLex p).1) (f (ofLex q).1) / 2) σ ≤
        edgeProd (fun p q => skew i (g (ofLex p).1) (g (ofLex q).1) / 2) σ := by
  let s := Finset.univ.filter fun k => k < σ k
  let V (p q : Fin n ×ₗ Bool) := skew i (f (ofLex p).1) (f (ofLex q).1) / 2
  have hv (p q) : 0 ≤ V p q ∧ V p q ≤ 1 := by
    have h1 := skew_bounds (hf.1 (ofLex p).1) (hf.1 (ofLex q).1)
    unfold V
    constructor <;> linarith [h1.1,h1.2]
  have h1 := (mem_matchings.mp hσ).2
  calc
    _ ≤ r ^ s.card * edgeProd V σ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr hr' (Finset.card_le_univ _))
        (Finset.prod_nonneg fun k _ => (hv k _).1)
    _ = ∏ k ∈ s, r * V k (σ k) := by rw [Finset.prod_mul_distrib,Finset.prod_const]; rfl
    _ ≤ _ := by
      refine Finset.prod_le_prod₀ (fun k _ => mul_nonneg hr (hv k _).1) fun p hp => ?_
      by_cases he : (ofLex p).1 = (ofLex (σ p)).1
      · have hp' := (h1 p).mp (Finset.mem_filter.mp hp).2.ne'
        have hq := (h1 (σ p)).mp fun h => (h1 p).mpr hp' (σ.injective h)
        have hd : (ofLex p).1 ∈ D := by
          by_contra hn
          exact (h1 p).mpr hp' (by
            rw [← Duration.single_seat hq (he ▸ hn),← he,Duration.single_seat hp' hn])
        unfold V
        rw [← he,skew_self (hf.2 _ hd),zero_div,mul_zero]
        exact div_nonneg (skew_bounds (hg _) (hg _)).1 zero_le_two
      · exact (mul_le_of_le_one_right hr (hv p _).2).trans (hpos _ _ he)

/-- One fixed set of directions suffices, uniformly in the subset of double labels. -/
theorem compare_direction (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hg : ∀ k, ∑ a ∈ Finset.univ.erase i, g k a ^ 2 ≤ 1)
    (hpos : ∀ k l, k ≠ l → 0 < skew i (g k) (g l)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℕ) (x : Fin n → Site) (f : Fin n → Fin N → ℝ)
      (D : Finset (Fin n)), Admissible i f D →
        Circle.word i j ν R f x Finset.univ D ≤ C * Circle.word i j ν R g x Finset.univ D := by
  obtain ⟨d,hd,hd'⟩ := exists_lower (fun z : Fin n × Fin n => skew i (g z.1) (g z.2) / 2)
    (fun z => z.1 ≠ z.2) fun z hz => half_pos (hpos _ _ hz)
  let r := min 1 d
  have hr : 0 < r := by positivity
  have hs (k l) (hkl : k ≠ l) : r ≤ skew i (g k) (g l) / 2 :=
    (min_le_right _ _).trans (hd' (k,l) hkl)
  refine ⟨(r ^ Fintype.card (Fin n ×ₗ Bool))⁻¹,by positivity,fun R x f D hf => ?_⟩
  have hD := (Growth.profile h hij).double_pos R
  rw [le_inv_mul_iff₀ (by positivity),Circle.word,Circle.word,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine le_of_tendsto_of_tendsto ((Circle.tendsto_pack h hij f x Finset.univ D).const_mul _)
    (Circle.tendsto_pack h hij g x Finset.univ D) (.of_forall fun m => ?_)
  simp only [Circle.tour_pack,Circle.pack,Circle.wire,← mul_div_assoc,Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ hσ => ?_) ENNReal.toReal_nonneg
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right (compare_matching hσ hf hg hr.le (min_le_left _ _) hs) ?_
  exact ((Circle.wick_bound hij (Circle.strength h m)
    (fun p : Fin n ×ₗ Bool => dyadicProjection m (x (ofLex p).1)) (seats Finset.univ D)
      (q := 1) (fun _ => one_pos) le_rfl).1 σ hσ).1

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
