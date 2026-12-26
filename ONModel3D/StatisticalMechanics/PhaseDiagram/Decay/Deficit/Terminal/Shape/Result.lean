module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Shape.Sum
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Start

/-! The weighted static estimate on each suborder. The distinguished slot can be
deleted, leaving no width loss. The empty order is covered by the mass alone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Far

open Finset MeasureTheory Table.Partition

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {s w A M u q γ : ℝ} {R r L : ℕ} {p t : ℤ}
  {E H F : (SpinConfiguration N → ℝ) → ℝ} {B : Finset (Fin r)} {e : Fin r}
  {D : Finset Site}

theorem table_eq :
    Cap.table A L R p (scaled i j ν R D) H (Cap.slots A R p e (band D t u R)) B =
      weighted D A L R r p (fun a : ↥B => actual D A R r p e t u a.val)
        (Tensor.third H (signalAt i j ν R)) := by
  funext x σ
  rw [Cap.table,mask_actual,weighted,restrict,clip]
  split_ifs
  · rw [mul_one]
    rfl
  · simp

theorem factor_le (x : ↥B → ↥D) : factor A L R r p x ≤ 1 := by
  refine Real.sqrt_le_iff.mpr ⟨zero_le_one,?_⟩
  rw [one_pow]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg
    (sum_nonneg fun _ _ => Shape.load_nonneg _ _ _) (Nat.cast_nonneg _)))

theorem empty (hF : Positive ν.toMeasure F) (h₁ : |F (fun _ => 1)| ≤ 1)
    (hq : 2 ≤ q) {Z : (↥(∅ : Finset (Fin r)) → ↥D) → SpinConfiguration N → ℝ}
    (he : ∀ x σ, Z x σ = factor A L R r p x) :
    Schatten.norm q (gram F Z) ^ (1/2:ℝ) ≤ 1 := by
  let : IsEmpty ↥(∅ : Finset (Fin r)) := ⟨fun a => notMem_empty _ a.property⟩
  rw [← Real.sqrt_eq_rpow]
  refine Real.sqrt_le_iff.mpr ⟨zero_le_one,?_⟩
  rw [one_pow]
  have h (x y) : |gram F Z x y| ≤ 1 := by
    let d := factor A L R r p x * factor A L R r p y
    have h₀ : 0 ≤ d := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hd : d ≤ 1 :=
      (mul_le_of_le_one_left (Real.sqrt_nonneg _) (factor_le _)).trans (factor_le _)
    have hz : (fun σ => Z x σ * Z y σ) = fun _ => d * 1 := by
      funext σ
      rw [he,he,mul_one]
    rw [gram,Matrix.of_apply,hz,hF.smul,abs_mul,abs_of_nonneg h₀]
    exact (mul_le_of_le_one_left (abs_nonneg _) hd).trans h₁
  refine (norm_size hq (gram F Z)).trans ?_
  simp only [size,Fintype.sum_prod_type,univ_unique,sum_singleton,Real.sqrt_sq_eq_abs]
  exact h _ _

theorem weighted_bound (h : Center.Input i j ν s w A M R r p E H F)
    (hF : Positive ν.toMeasure F)
    (hm : Center.Mode q γ) (hc : Absorbs (slab s w R) A (3*Center.pay M) L R r p)
    (hco : 32*Center.cost r ≤ (r:ℝ)^(0.35:ℝ)) (h₂ : 2 ≤ (r:ℝ)^(0.01:ℝ))
    (e : Fin r) (t : ℤ) (u : ℝ) (hu : 1/R ≤ u) (hu' : u ≤ 1) (B : Finset (Fin r)) :
    Schatten.norm q (gram F (Cap.table A L R p (scaled i j ν R (slab s w R)) H
      (Cap.slots A R p e (band _ t u R)) B)) ^ (1/2:ℝ) ≤
      (r:ℝ)^((0.37:ℝ)*r) * Cap.factor e (u^(γ/2)) B := by
  rw [table_eq,Cap.factor]
  let X := fun a : ↥B => actual (slab s w R) A R r p e t u a.val
  have hx (a) : X a ⊆ ahead (slab s w R) A R r p := actual_sub _
  have hj : Fintype.card ↥B ≤ r := by simpa using card_le_univ B
  by_cases hb : e ∈ B
  · rw [ite_eq_left hb]
    exact sum h hF hm hc hj hco h₂ hx hu hu' ⟨e,hb⟩ actual_mark
  rw [ite_eq_right hb,mul_one]
  rcases B.eq_empty_or_nonempty with rfl | ⟨a,ha⟩
  · refine le_trans (empty (A := A) (L := L) (R := R) (p := p) hF h.mass hm.two ?_)
      (Real.one_le_rpow h.region.order' (by positivity))
    let : IsEmpty ↥(∅ : Finset (Fin r)) := ⟨fun a => notMem_empty _ a.property⟩
    intro x σ
    simp [weighted,restrict,clip,third_eq,removed_empty]
  · simpa only [Real.one_rpow,mul_one] using
      sum h hF hm hc hj hco h₂ hx (hu.trans hu') le_rfl ⟨a,ha⟩
        (t := 0) (fun _ h => all_levels (mem_filter.mp (hx _ h)).1)


theorem power (h : Center.Input i j ν s w A M R r p E H F)
    (hF : Positive ν.toMeasure F)
    (hc : Absorbs (slab s w R) A (3*Center.pay M) L R r p)
    (hco : 32*Center.cost r ≤ (r:ℝ)^(0.35:ℝ)) (h₂ : 2 ≤ (r:ℝ)^(0.01:ℝ)) :
    Power A L R r p (scaled i j ν R (slab s w R)) H F := by
  intro e t u hu hu' B
  have he := weighted_bound h hF .cap hc hco h₂ e t u hu hu' B
  rwa [show (1:ℝ)/25/2 = 1/50 by norm_num] at he

theorem opening (h : Center.Input i j ν s w A M R r p E H F)
    (hF : Positive ν.toMeasure F)
    (hc : Absorbs (slab s w R) A (3*Center.pay M) L R r p)
    (hco : 32*Center.cost r ≤ (r:ℝ)^(0.35:ℝ)) (h₂ : 2 ≤ (r:ℝ)^(0.01:ℝ)) :
    Opening A L R r p (scaled i j ν R (slab s w R)) H F := by
  intro e t u hu hu'
  have he := weighted_bound h hF .start hc hco h₂ e t u hu hu' univ
  rwa [show (1:ℝ)/8/2 = 1/16 by norm_num,Cap.factor,ite_eq_left (mem_univ _)] at he


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Far
end
