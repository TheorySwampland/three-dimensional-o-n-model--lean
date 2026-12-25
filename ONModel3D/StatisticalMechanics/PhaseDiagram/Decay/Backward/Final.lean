module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Settle
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg.Cap
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg.Second
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Null.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Null.Mean
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Constant.Expansion
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Constant.Bounded
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Frame.Result

/-! The comparison of two scales, reconnect/backward.md (2), (3), under quadratic growth of
the susceptibility, from the independence of most pairs of double labels alone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward

open Filter MeasureTheory Finset
open Combine (IsShell)
open Threshold (BoundaryState)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {a b C : ℝ}
  {I : ℕ → Finset Site}

theorem IsMarked.mono (h : BoundaryState β ν) (hij : i ≠ j) {θ θ' ε : ℝ} {m n : ℕ}
    (hm : IsMarked i j ν a b C θ ε I m n) (hθ : θ' ≤ θ) : IsMarked i j ν a b C θ' ε I m n := by
  classical
  intro w hw k hk
  refine le_trans (Nat.cast_le.mpr (card_le_card fun y hy => ?_)) (hm w hw k hk)
  obtain ⟨h1, h2⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨h1, h2.trans_le ?_⟩
  have hc : 0 < Ratio.relative i j ν m := div_pos (Growth.double_pos h hij _)
    (mul_pos (Real.sqrt_pos.mpr two_pos) (Growth.axial_pos h hij _))
  have hA := arm_pos h hij hw (k := k) (by have := (mem_Icc.mp hk).1; omega)
  gcongr

theorem Marked.mono (h : BoundaryState β ν) (hij : i ≠ j) {θ θ' : ℝ} (hm : Marked i j ν a b C θ I)
    (hθ : θ' ≤ θ) : Marked i j ν a b C θ' I := by
  intro ε hε
  obtain ⟨δ, hδ, κ, hκ, M, n₀, hm⟩ := hm ε hε
  exact ⟨δ, hδ, κ, hκ, M, n₀, fun m hm' n hn hs hu =>
    IsMarked.mono h hij (hm m hm' n hn hs hu) hθ⟩

/-- Admissible sets of inner sites exist. -/
theorem exists_patch (h : BoundaryState β ν) (hij : i ≠ j) (hr : Chain.Regular i j ν) (ha : 0 < a)
    (hab : a < b) : ∃ I : ℕ → Finset Site, Patch i j ν a b I := by
  classical
  obtain ⟨e, s, he, hs, hI⟩ := Leg.cap_lower h hij hr ha hab
  let good (m : ℕ) (S : Finset Site) : Prop := S ⊆ shell a b (2 ^ m) ∧
    s * ((2 ^ m : ℕ) : ℝ) ^ 3 ≤ (S.card : ℝ) ∧
      ∀ y ∈ S, e * double i j ν (2 ^ m) ^ 2 ≤ charge i j 2 ν y
  refine ⟨fun m => if hm : ∃ S, good m S then hm.choose else ∅, s, e, hs, he, ?_⟩
  filter_upwards [hI] with m hm
  have hm : ∃ S, good m S := hm
  rw [dite_eq_left hm]
  exact hm.choose_spec

/-- The comparison of two scales from independent pairs, for a fixed bound `δ` of the change of
the second charge, with all inputs at the same `δ`. -/
theorem inward_of_within (hN : 3 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) (ha : 0 < a) (hab : a < b) :
    ∃ C₀, ∀ C, C₀ ≤ C → ∀ δ : ℝ, (∀ d : ℝ, 0 < d → Within i j ν δ (IsPairs i j ν a b C d)) →
      (∃ θ : ℝ, 0 < θ ∧ Within i j ν δ (IsSecond i j ν (a / 2) (2 * b) (2 * C) θ)) →
      (∃ θ : ℝ, 0 < θ ∧ Within i j ν δ (IsSecond i j ν a b C θ)) →
      (∃ ρ : ℝ, 1 < ρ ∧ ρ < 3 / 2 ∧ ∃ K : ℝ, Within i j ν δ (IsSix i j ν a b C ρ K)) →
      ∃ K : ℝ, 0 < K ∧ Within i j ν δ fun m n =>
        Combine.floor i j ν a b C m ≤ K * Combine.floor i j ν a b C n := by
  have hN' : 2 ≤ N.val := by omega
  have hn := Frame.newtonian hN' h hij hq
  have hr := Chain.regular hN' h hij ⟨hn, Frame.wick hN' h hij hq⟩
  obtain ⟨I, hI⟩ := exists_patch h hij hr ha hab
  obtain ⟨C₀, hC₀⟩ := inward_at hN h hij hn ha hab hI
  refine ⟨C₀, fun C hC δ hp hs₁ hs₂ hK => ?_⟩
  obtain ⟨θ₁, hθ₁, h₁⟩ := hs₁
  obtain ⟨θ₂, hθ₂, κ₂, hκ₂, M₂, n₂, h₂⟩ := hs₂
  obtain ⟨κ, hκ, M, n₀, hm⟩ := marked_at hN' h hij hq ha (ha.trans hab) hp hθ₁ h₁ hI
    (by norm_num : (0 : ℝ) < 1 / 6)
  have hu (m : ℕ) : 0 ≤ Ratio.relative i j ν m := (div_pos (Growth.double_pos h hij _)
    (mul_pos (Real.sqrt_pos.mpr two_pos) (Growth.axial_pos h hij _))).le
  exact hC₀ C hC (min (θ₁ / 16) θ₂) (lt_min (by positivity) hθ₂) δ
    ⟨κ, hκ, M, n₀, fun m hm' n hn' hs hd => (hm m hm' n hn' hs hd).mono h hij (min_le_left _ _)⟩
    ⟨κ₂, hκ₂, M₂, n₂, fun m hm' n hn' hs hd w hw =>
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (hu m)).trans (h₂ m hm' n hn' hs hd w hw)⟩ hK

/-- The comparison of two scales from independent pairs. -/
theorem inward_of_pairs (hN : 3 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) (ha : 0 < a) (hab : a < b) :
    ∃ C₀, ∀ C, C₀ ≤ C → Pairs i j ν a b C → Combine.Inward i j ν a b C := by
  have hN' : 2 ≤ N.val := by omega
  have hb : 0 < b := ha.trans hab
  have hn := Frame.newtonian hN' h hij hq
  have hf : Chain.IsFree i j ν := ⟨hn, Frame.wick hN' h hij hq⟩
  have hr := Chain.regular hN' h hij hf
  have hbd := Chain.bounded h hij hr hf
  have hnull := Chain.null h hij hbd hf
  have he := Chain.expansion h hij hf hr hnull (Chain.collar_mean h hij hbd hf)
  have hpos := Chain.positive h hij hr hbd hnull he
  obtain ⟨I, hI⟩ := exists_patch h hij hr ha hab
  obtain ⟨C₀, hC₀⟩ := inward hN h hij hn ha hab hI
  refine ⟨C₀, fun C hC hp => ?_⟩
  obtain ⟨θ₁, hθ₁, h₁⟩ := Leg.second_arm h hij hf hr hnull he hpos (half_pos ha) (2 * b) (2 * C)
  obtain ⟨θ₂, hθ₂, h₂⟩ := Leg.second_arm h hij hf hr hnull he hpos ha b C
  have hu (m : ℕ) : 0 ≤ Ratio.relative i j ν m := (div_pos (Growth.double_pos h hij _)
    (mul_pos (Real.sqrt_pos.mpr two_pos) (Growth.axial_pos h hij _))).le
  have hM := marked hN' h hij hq ha hb hp hθ₁ h₁ hI
  exact hC₀ C hC (min (θ₁ / 16) θ₂) (lt_min (by positivity) hθ₂)
    (hM.mono h hij (min_le_left _ _)) (Second.mono h₂ hu (min_le_right _ _))
      (Leg.six_label h hij hr ha b C)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward
end
