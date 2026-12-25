module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Remain

/-! The readings along a scheme approximate every centred tame function,
moderate.md, section 四. The error doubles at every step, and the number of steps is
finite. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep

open MeasureTheory Function

variable {I C : Type} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]
  {ι : Type} [Fintype ι] [LinearOrder ι]
  {D : Data I C} {ρ : Table I C → ℝ} {floor : I → Table I C → ℝ} {ε : ℝ}
  {F : Table I C → ℝ} {A : Scheme ι I C}

omit [DecidableEq I] [DecidableEq C] in
theorem Density.integral_law (hρ : Density D ρ floor) (f : Table I C → ℝ) :
    ∫ z, f z ∂D.law = ∫ z, f z * ρ z ∂base I C := by
  rw [hρ.law_eq, integral_withDensity_eq_integral_toReal_smul
    hρ.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [ENNReal.toReal_ofReal (hρ.nonneg z), smul_eq_mul, mul_comm]

omit [DecidableEq I] [DecidableEq C] in
theorem Density.ae_ne_zero (hρ : Density D ρ floor) : ∀ᵐ z ∂D.law, ρ z ≠ 0 := by
  rw [hρ.law_eq, ae_withDensity_iff hρ.measurable.ennreal_ofReal]
  refine ae_of_all _ fun z hz h => hz ?_
  rw [h, ENNReal.ofReal_zero]

section Bound

variable (hD : D.Valid) (hρ : Density D ρ floor) (hS : StepBound D ρ) (hA : A.Proper)
  (hε : 0 < ε) (hF : Tame F)
include hD hρ hS hA hε hF

omit hD hA hε hS hF in
private theorem tame_slack (κ : I × C) {G : Table I C → ℝ} (hG : Tame G) (S : Finset (I × C))
    (hflux : κ ∉ S → Tame (D.flux κ (solution D ρ ε S κ G).1 (solution D ρ ε S κ G).2.1)) :
    Tame (slack D ρ ε κ G S) := by
  by_cases h : κ ∈ S
  · have he : slack D ρ ε κ G S = fun _ => 0 := funext fun z => by simp only [slack, h, ite_true]
    exact he ▸ Tame.const 0
  · have he : slack D ρ ε κ G S = fun z => expect ρ (insert κ S) (fun y => G y -
        D.flux κ (solution D ρ ε S κ G).1 (solution D ρ ε S κ G).2.1 y) z - expect ρ S G z :=
      funext fun z => by simp only [slack, h, ite_false]
    exact he ▸ ((hG.sub (hflux h)).expect hρ.tame hρ.nonneg _).sub
      (hG.expect hρ.tame hρ.nonneg _)

theorem integral_rest_le (h0 : ∫ z, F z ∂D.law = 0) (s : Finset ι)
    (hs : ∀ j ∈ s, ∀ i < j, i ∈ s) : ∫ z, rest D ρ ε F A s z ^ 2 ∂D.law ≤
      2 * Fintype.card (Finset (I × C)) * (2 ^ s.card - 1) * ε := by
  induction s using Finset.induction_on_max with
  | empty =>
    have h (z : Table I C) : rest D ρ ε F A ∅ z = 0 := by
      have h1 : A.seen ∅ z = ∅ := by simp [Scheme.seen]
      rw [rest, h1, expect, marginal]
      simp only [Finset.piecewise_empty, remains, Finset.sum_empty, sub_zero]
      rw [← hρ.integral_law, h0, zero_div]
    simp [h]
  | insert j s hj ih =>
    have hs' : s = Finset.univ.filter (· < j) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hj i, fun hi => ?_⟩
      exact (Finset.mem_insert.mp (hs j (Finset.mem_insert_self _ _) i hi)).resolve_left hi.ne
    have hjs : j ∉ s := fun h => (hj j h).false
    have h1 := ih fun k hk i hi => (Finset.mem_insert.mp
      (hs k (Finset.mem_insert_of_mem hk) i hi)).resolve_left (hi.trans (hj k hk)).ne
    let G := remains D ρ ε F A s
    have hG : Tame G := tame_remains hD hS hA hε hF s
    have ht (S) : Tame (slack D ρ ε (A.coord j) G S) :=
      tame_slack hρ _ hG S fun h =>
        hD.tame_flux (hS.solves hε h hG).1.tame (hS.solves hε h hG).1.tame'
    have hr : Tame (rest D ρ ε F A s) :=
      tame_seen hA.measurable s fun S => hG.expect hρ.tame hρ.nonneg S
    have hr' : Tame (rest D ρ ε F A (insert j s)) :=
      tame_seen hA.measurable _ fun S =>
        (tame_remains hD hS hA hε hF (insert j s)).expect hρ.tame hρ.nonneg S
    have h2 (z : Table I C) : rest D ρ ε F A (insert j s) z ^ 2 ≤
        2 * rest D ρ ε F A s z ^ 2 + 2 * ∑ S, slack D ρ ε (A.coord j) G S z ^ 2 := by
      have h3 := rest_insert (D := D) (ρ := ρ) (ε := ε) (F := F) hA j z
      rw [← hs'] at h3
      rw [h3]
      have h4 : ((A.act j).indicator (fun z => slack D ρ ε (A.coord j) G (A.past j z) z) z) ^ 2 ≤
          ∑ S, slack D ρ ε (A.coord j) G S z ^ 2 := by
        by_cases hz : z ∈ A.act j
        · rw [Set.indicator_of_mem hz]
          exact Finset.single_le_sum (f := fun S => slack D ρ ε (A.coord j) G S z ^ 2)
            (fun S _ => sq_nonneg _) (Finset.mem_univ _)
        · rw [Set.indicator_of_notMem hz]
          simpa using Finset.sum_nonneg fun S (_ : S ∈ Finset.univ) =>
            sq_nonneg (slack D ρ ε (A.coord j) G S z)
      nlinarith only [h4, sq_nonneg (rest D ρ ε F A s z -
        (A.act j).indicator (fun z => slack D ρ ε (A.coord j) G (A.past j z) z) z)]
    have hi := (hr.pow 2).integrable hD
    have hi' (S) := ((ht S).pow 2).integrable hD
    have h5 : ∫ z, rest D ρ ε F A (insert j s) z ^ 2 ∂D.law ≤
        2 * ∫ z, rest D ρ ε F A s z ^ 2 ∂D.law +
          2 * ∑ S, ∫ z, slack D ρ ε (A.coord j) G S z ^ 2 ∂D.law := by
      rw [← integral_const_mul, ← integral_finsetSum _ fun S _ => hi' S, ← integral_const_mul,
        ← integral_add (hi.const_mul 2) ((integrable_finsetSum _ fun S _ => hi' S).const_mul 2)]
      exact integral_mono ((hr'.pow 2).integrable hD)
        ((hi.const_mul 2).add ((integrable_finsetSum _ fun S _ => hi' S).const_mul 2)) h2
    have h6 : ∑ S, ∫ z, slack D ρ ε (A.coord j) G S z ^ 2 ∂D.law ≤
        Fintype.card (Finset (I × C)) * ε := by
      refine (Finset.sum_le_sum fun S _ => integral_slack_le hS hε hG S).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Finset.card_insert_of_notMem hjs, pow_succ]
    linarith only [h1, h5, h6]

theorem integral_remains_le (h0 : ∫ z, F z ∂D.law = 0) :
    ∫ z, remains D ρ ε F A Finset.univ z ^ 2 ∂D.law ≤
      2 * Fintype.card (Finset (I × C)) * (2 ^ Fintype.card ι - 1) * ε := by
  refine Eq.trans_le ?_ (integral_rest_le hD hρ hS hA hε hF h0 Finset.univ
    fun _ _ _ _ => Finset.mem_univ _)
  refine integral_congr_ae (hρ.ae_ne_zero.mono fun z hz => ?_)
  have h1 : A.seen Finset.univ z = Finset.univ := by
    ext κ
    obtain ⟨j, hj, hκ⟩ := hA.full z κ
    simp only [Finset.mem_univ, iff_true]
    exact Scheme.mem_seen.mpr ⟨j, Finset.mem_univ j, hj, hκ⟩
  simp only [rest, h1, expect_univ hz]

end Bound

/-- (B) of Input.lean from the density of the readings in one coordinate. -/
theorem solve_bound (hD : D.Valid) (hρ : Density D ρ floor) (hS : StepBound D ρ) :
    SolveBound D := by
  intro ι _ _ F hF ε hε
  let B : ℝ := 2 * Fintype.card (Finset (I × C)) * (2 ^ Fintype.card ι - 1)
  have hB : 0 ≤ B := mul_nonneg (by positivity) (sub_nonneg.mpr (one_le_pow₀ one_le_two))
  let δ := ε / (B + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  let G (z : Table I C) := F z - ∫ y, F y ∂D.law
  have hG : Tame G := hF.sub (.const _)
  have := hD.probability
  have h0 : ∫ z, G z ∂D.law = 0 := by
    rw [integral_sub (hF.integrable hD) (integrable_const _)]
    simp
  refine ⟨fun A j => (solve D ρ δ G A j).1, fun A j => (solve D ρ δ G A j).2.1,
    fun A j => (solve D ρ δ G A j).2.2, fun A hA => ⟨solve_admissible hD hS hA hδ hG, ?_⟩,
    fun A A' j h => ?_⟩
  · refine (integral_remains_le hD hρ hS hA hδ hG h0).trans ?_
    change B * δ ≤ ε
    rw [show B * δ = ε * (B / (B + 1)) by simp only [δ]; ring]
    exact mul_le_of_le_one_right hε.le ((div_le_one (by linarith)).mpr (by linarith))
  · simp only [solve_congr j h, and_self]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep
end
