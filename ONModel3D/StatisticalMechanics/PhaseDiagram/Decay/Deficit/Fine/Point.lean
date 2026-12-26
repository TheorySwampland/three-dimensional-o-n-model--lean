module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Input

/-! A bound for all mixed differences of the original joint cumulant. The scale L
is below some pair distance whenever a merge layer is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine

open Finset MeasureTheory Cumulant

variable {ι : Type} [Fintype ι] [DecidableEq ι] {x z : ι → Site}
  {d : ι → ℕ} {L M θ : ℝ} {D : Finset ι}

/-- Decay by the sizes of the cells. -/
def rate (D : Finset ι) (L : ℝ) (d : ι → ℕ) (θ : ℝ) : ℝ :=
  ∏ i ∈ D, (L/d i)^(-θ)

omit [DecidableEq ι] [Fintype ι] in
theorem rate_nonneg (hL : 0 ≤ L) : 0 ≤ rate D L d θ :=
  prod_nonneg fun _ _ => by positivity

omit [DecidableEq ι] [Fintype ι] in
theorem rate_pos (hL : 0 < L) (hd : ∀ i ∈ D, 1 ≤ d i) : 0 < rate D L d θ := by
  refine prod_pos fun i hi => ?_
  have := hd i hi
  positivity

omit [Fintype ι] in
theorem rate_union {E : Finset ι} (h : Disjoint D E) :
    rate (D ∪ E) L d θ = rate D L d θ * rate E L d θ := prod_union h

omit [Fintype ι] [DecidableEq ι] in
theorem rate_anti {θ' : ℝ} (hd : ∀ i ∈ D, 1 ≤ L/d i) (h : θ ≤ θ') :
    rate D L d θ' ≤ rate D L d θ := by
  refine prod_le_prod₀ (fun i hi => Real.rpow_nonneg (zero_le_one.trans (hd i hi)) _) fun i hi =>
    Real.rpow_le_rpow_of_exponent_le (hd i hi) (neg_le_neg h)

/-- Diameter condition on the base point. -/
def Across (M L : ℝ) (x : ι → Site) : Prop :=
  M ≤ L → ∃ k l u, L < |(x k u : ℝ) - x l u|

/-- Mixed difference of a table at one tuple. -/
def mixed (D : Finset ι) (f : (ι → Site) → ℝ) (x z : ι → Site) : ℝ :=
  alt D fun U => f (shifted x z U)

/-- Input to position counting. -/
def Pointwise (M L A : ℝ) (f : (ι → Site) → ℝ) : Prop :=
  ∀ x z d T, Across M L x → Retain M L x z d T →
    |mixed T f x z| ≤ A * rate T L d (1/4) * Count.fullPrice L x

variable {N : ℕ+} {β ρ : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

theorem kernel_point (h : Setting β ν i j) (hρ₀ : 1 ≤ ρ) (hρ : ρ ≤ 1.0001) (C₀ : ℝ) :
    ∃ n₀ : ℕ, 15 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ R : ℕ, 1 ≤ R → IsRecord (double i j ν) ρ C₀ R →
      ∀ L : ℝ, 1 ≤ L → L ≤ R → ∀ (ι : Type) [Fintype ι] [DecidableEq ι], 2 ≤ Fintype.card ι →
        26 * Fintype.card ι ≤ n →
          Pointwise ((n:ℝ)^20) L ((n:ℝ)^(3054 * Fintype.card ι) *
            (double i j ν R * (R/L)^ρ)^Fintype.card ι) (Count.kernel (ι := ι) i j ν) := by
  obtain ⟨n₀,h₀,hp⟩ := sample_point h hρ₀ hρ C₀
  refine ⟨n₀,h₀,fun n hn R hR hrec L hL hLR ι _ _ hr hm x z d T hw ht => ?_⟩
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  let B := (univ : Finset ι).map (.some : ι ↪ Option ι)
  have hB : #B = Fintype.card ι := by rw [card_map, card_univ]
  have ha (k : ι) : some k ∈ B := mem_map.2 ⟨k, mem_univ k, rfl⟩
  have hD : Family {B} := ⟨by simp, fun C hC => by rw [mem_singleton.1 hC, hB]; exact hr⟩
  have hW : Wide ((n:ℝ)^20) L {B} x := by
    intro hML C hC
    obtain ⟨k,l,u,hkl⟩ := hw hML
    rw [mem_singleton.1 hC]
    exact .inr ⟨k,l,u,ha k,ha l,hkl⟩
  have e : mixed T (Count.kernel i j ν) x z =
      alt T (fun U => sample i j ν (fun _ => 0) {B} (shifted x z U)) :=
    alt_congr fun _ _ => Count.kernel_eq _
  rw [e]
  exact hp n hn R hR hrec L hL hLR ι (by omega) hm {B} hD
    (fun k => ⟨B,mem_singleton_self _,ha k⟩) (by rw [sum_singleton,hB]; omega) x z d T hW ht

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end
