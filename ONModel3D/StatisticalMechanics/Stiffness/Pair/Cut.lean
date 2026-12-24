module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Result
public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Shared
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Quench
public import ONModel3D.StatisticalMechanics.Stiffness.Pair.Statement

/-! One family of rough cuts serves all windows with the quadrant derivatives, the
rotations of single spins and the conditional covariances with the products of
neighbouring spins, continuity/scalar-variance/equality.md, (3) to (5), and
continuity/plane-stiffness.md, (8). A budget with a random weight bounds the
averages of order 3/2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair

open Filter MeasureTheory
open Color (shade cover quench IsAligned Disintegrates)
open Cut (extent inset rough IsMixture IsWeight IsWindow IsBudget IsGood IsTurn turn blend gain
  jump inner outer respond bondReading IsSignBound IsLoose SignDecay)
open Decouple (Budget HasRotation shared twirl)
open Mark (Axes)
open Markov (lower)
open scoped ENNReal Topology

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {K : Site → SpinConfiguration N → ℝ}

/-- The single terms of a budget with a random weight. -/
theorem integrable_weighted {f : Site → SpinConfiguration N → ℝ} {c : ℝ}
    (hm : ∀ x, AEStronglyMeasurable (f x) (shade E ν).toMeasure) (hK : IsWeight E ν K)
    (h : ∑' x, ∫⁻ η, ‖f x η / K x η‖ₑ ^ 2 ∂(shade E ν).toMeasure ≤ ENNReal.ofReal c) (hc : 0 ≤ c) :
    (∀ x, MemLp (fun η => f x η / K x η) 2 (shade E ν).toMeasure) ∧ ∀ Z : Finset Site,
      ∑ x ∈ Z, ∫ η, (f x η / K x η) ^ 2 ∂(shade E ν).toMeasure ≤ c := by
  have hm' (x : Site) : AEStronglyMeasurable (fun η => f x η / K x η) (shade E ν).toMeasure :=
    ((hm x).aemeasurable.div (hK.measurable x).aemeasurable).aestronglyMeasurable
  have hi (x : Site) : MemLp (fun η => f x η / K x η) 2 (shade E ν).toMeasure := by
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      (hm' x)]
    have h1 := (_root_.le_tsum _ x).trans h
    simpa using h1.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi, fun Z => ?_⟩
  have e (x : Site) : ENNReal.ofReal (∫ η, (f x η / K x η) ^ 2 ∂(shade E ν).toMeasure) =
      ∫⁻ η, ‖f x η / K x η‖ₑ ^ 2 ∂(shade E ν).toMeasure := by
    rw [ofReal_integral_eq_lintegral_ofReal (hi x).integrable_sq (ae_of_all _ fun _ => sq_nonneg _)]
    refine lintegral_congr fun η => ?_
    rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), ← Real.eNorm_eq_ofReal_abs]
  rw [← ENNReal.ofReal_le_ofReal_iff hc, ENNReal.ofReal_sum_of_nonneg fun x _ =>
    integral_nonneg fun η => sq_nonneg _]
  simp only [e]
  exact (_root_.sum_le_tsum Z).trans h

/-- A budget with a random weight gives a budget of order 3/2. -/
theorem budget_of_weighted (ht : IsTranslationInvariant ν) (hK : IsWeight E ν K)
    {f : ℕ → Site → SpinConfiguration N → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hm : ∀ᶠ R in atTop, ∀ x, AEStronglyMeasurable (f R x) (shade E ν).toMeasure)
    (h : ∀ᶠ R : ℕ in atTop, ∑' x, ∫⁻ η, ‖f R x η / K x η‖ₑ ^ 2 ∂(shade E ν).toMeasure ≤
      ENNReal.ofReal (c / (R:ℝ) ^ 2)) :
    Budget ν (3/2) 0 fun R x σ => f R x (cover E σ) := by
  intro m
  let κ := ∫ η, K 0 η ^ 6 ∂(shade E ν).toMeasure
  have hκ : 0 ≤ κ := integral_nonneg fun η => by positivity
  refine ⟨c + (2 * m + 1) ^ 3 * κ, ?_⟩
  filter_upwards [hm, h, eventually_ge_atTop 1] with R hm hR hR1
  obtain ⟨hi, hs⟩ := integrable_weighted hm hK hR (by positivity)
  have hr (x : Site) : AEStronglyMeasurable (fun η => |f R x η| ^ (3/2 : ℝ)) (shade E ν).toMeasure :=
    ((hm x).aemeasurable.norm.pow_const _).aestronglyMeasurable
  have hp (x : Site) : MemLp (f R x) (ENNReal.ofReal (3/2)) (shade E ν).toMeasure := by
    rw [← integrable_norm_rpow_iff (hm x) (by simp) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by norm_num)]
    refine ((hi x).integrable_sq.add (hK.integrable_pow ht x 6).1).mono' (hr x) (ae_of_all _ fun η => ?_)
    have h1 := hK.one_le x η
    have h2 := Cut.rpow_mul_le (abs_nonneg (f R x η / K x η)) h1
    have h3 : |f R x η / K x η| * K x η = |f R x η| := by
      rw [abs_div, abs_of_pos (zero_lt_one.trans_le h1), div_mul_cancel₀ _ (zero_lt_one.trans_le h1).ne']
    rw [h3, sq_abs] at h2
    rw [Real.norm_of_nonneg (by positivity)]
    exact h2
  have hcov : MeasurePreserving (cover E) ν.toMeasure (shade E ν).toMeasure :=
    ⟨(Color.continuous_cover E).measurable, rfl⟩
  refine ⟨fun x _ => (hp x).comp_measurePreserving hcov, ?_⟩
  rw [Real.rpow_zero, mul_one]
  refine Cut.macro_le hR1 hκ ?_
  have h1 := Cut.average_le (μ := (shade E ν).toMeasure) (f := f R) (k := K) (κ := κ) hR1
    (box (m * R)) hK.one_le (fun x _ => (hi x).integrable_sq) (fun x => (hK.integrable_pow ht x 6).1)
    (fun x => (hK.integrable_pow ht x 6).2.le) (hs _)
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) h1
  exact (Color.integral_shade E ν (G := fun η => ((R:ℝ) ^ (5/2 : ℝ) * |f R x η|) ^ (3/2 : ℝ))
    (((hm x).aemeasurable.norm.const_mul _).pow_const _).aestronglyMeasurable).symm

theorem Budget.of_zero {p θ : ℝ} (hθ : 0 ≤ θ) {F : ℕ → Site → SpinConfiguration N → ℝ}
    (h : Budget ν p 0 F) : Budget ν p θ F := by
  intro M
  obtain ⟨C, hC⟩ := h M
  refine ⟨max C 0, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 1] with R h1 hR
  refine ⟨h1.1, h1.2.trans ?_⟩
  rw [Real.rpow_zero, mul_one]
  refine (le_max_left C 0).trans (le_mul_of_one_le_right (le_max_right _ _) ?_)
  exact Real.one_le_rpow (by exact_mod_cast hR) hθ

/-- One family of rough cuts with all budgets. -/
theorem hasCut (hβ : 0 < β) (h : IsPhase β ν) (hE : IsAligned E ν) : HasCut β E ν := by
  obtain ⟨w, hw, CJ, hCJ, p, hj⟩ := Cut.Random.exists_cutLaw
  have hd := Cut.disintegrates hβ h hE
  have hs := Cut.signDecay hβ h hE
  have hp := Cut.patchBound (Cut.two_le_of_axes E) hβ h
  obtain ⟨CD, hCD, hturn⟩ := Cut.exists_turn (Cut.hasRotation h.gibbs)
  obtain ⟨K, hK, C, hC, hb⟩ := Cut.Sign.hasSignWeight hβ.le hs (p + 121)
  refine ⟨w, K, hw, hK, fun F hF => ?_⟩
  obtain ⟨Cf, hCf, hgood⟩ := Cut.exists_good hβ h hp hF
  obtain ⟨B, hCB, hB⟩ := Cut.exists_isBudget hβ h hd hs hw hCJ hj hCD hturn hK hC hb hCf hgood
  have hloose (S : Finset Site) (F : SpinConfiguration N → ℝ) (hF : Continuous F)
      (hS : DependsOn F ((S : Set Site)ᶜ)) := (hturn E S F hF hS).toIsLoose
  refine ⟨B, fun ε hε => ⟨⟨_, hB ε hε⟩, ?_, fun R => blend (extent R) (w ε R) (turn β E ν CD (F R)),
    ?_, ?_, fun θ hθ i => ?_⟩⟩
  · filter_upwards [hgood ε hε, hw ε hε] with R hg hm S hS
    have hl : DependsOn (F R) (lower 0 0) := hg.left.mono fun x hx => by
      have h0 : x 0 < 0 := hx
      exact h0.le
    exact ((hg.setting (Δ := turn β E ν CD) hloose hm).close_single hβ h hl hg.spread
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hm.subset_box hS), hS⟩)).trans
        (mul_le_mul_of_nonneg_right hCB hε.1.le)
  · filter_upwards [hgood ε hε, hw ε hε] with R hg hm
    obtain ⟨a1, a2, a3, a4, a5⟩ := (hg.setting (Δ := turn β E ν CD) hloose hm).smooth
      fun S hS => (hturn E S (F R) hg.continuous (hg.exterior hS)).deriv
    exact ⟨a1, a3, a5⟩
  · exact Cut.budget_blend hCD hε.1 hloose (hw ε hε) (hj ε hε) (hgood ε hε)
  · have hz (S : Finset Site) (F : SpinConfiguration N → ℝ) (hF : Continuous F)
        (_ : DependsOn F ((S : Set Site)ᶜ)) := Cut.isLoose_zero (ν := ν) hCD hF S
    obtain ⟨b, hb0, hbb⟩ := Cut.exists_budget (w := w) (Δ := fun _ _ => 0) (Cut.isReading_bond E i)
      hβ.le h.gibbs hd hCD hz hw hCJ hj hK.measurable hK.one_le hC hb le_rfl hCf hgood
    have hcont : ∀ᶠ R in atTop, Continuous (rough β ν (extent R) (w ε R) (F R)) := by
      filter_upwards [hgood ε hε, hw ε hε] with R hg hm
      exact ((hg.setting (Δ := turn β E ν CD) hloose hm).smooth
        fun S hS => (hturn E S (F R) hg.continuous (hg.exterior hS)).deriv).1
    have h0 (R : ℕ) : blend (N := N) (extent R) (w ε R) (fun _ => 0) = 0 := by
      funext x σ
      simp [blend]
    have h1 := budget_of_weighted (f := fun R => respond β E (bondReading E i)
      (rough β ν (extent R) (w ε R) (F R)) 0) (c := b / ε) h.stationary hK (div_nonneg hb0 hε.1.le) (by
        filter_upwards [hcont] with R hc x
        exact (Cut.measurable_respond hβ.le (Cut.isReading_bond E i) hc
          (fun _ => continuous_const) x).aestronglyMeasurable) (by
        filter_upwards [hbb ε hε] with R hR
        simp only [h0] at hR
        rwa [div_div])
    have h2 := Budget.of_zero hθ.le h1
    intro M
    obtain ⟨c, hc⟩ := h2 M
    refine ⟨c, ?_⟩
    filter_upwards [hc, hcont] with R hR hH
    have e (x : Site) (σ : SpinConfiguration N) : respond β E (bondReading E i)
        (rough β ν (extent R) (w ε R) (F R)) 0 x (cover E σ) =
          shared β E (rough β ν (extent R) (w ε R) (F R)) (twirl E x (x + Pi.single i 1)) σ := by
      rw [← Cut.shared_eq hH i x (cover E σ)]
      simp only [shared, Color.quench_cover]
    simp only [e] at hR
    exact hR

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair
end
