module

public import ONModel3D.StatisticalMechanics.Stiffness.Decouple.Site
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The old and the new spin at one site are exchangeable under the conditional
law. If the increase of a reading with the size of the spin is at most T, the
mean change of the reading is at most four times the mean of T, up to the pairing
of the reading with a local function of conditional mean zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple

open Filter MeasureTheory Function

variable {N : ℕ+} {β : ℝ} {x : Site} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- Exchange the new spin with the old one. -/
def swap (x : Site) (p : Spin N × SpinConfiguration N) : Spin N × SpinConfiguration N :=
  (p.2 x, update p.2 x p.1)

theorem continuous_swap_site (x : Site) : Continuous (swap (N := N) x) :=
  ((continuous_apply x).comp continuous_snd).prodMk (continuous_replace x)

theorem continuous_odds_left (β : ℝ) (x : Site) (σ : SpinConfiguration N) :
    Continuous fun u : Spin N => odds β x u σ :=
  Continuous.comp (g := fun p : Spin N × SpinConfiguration N => odds β x p.1 p.2)
    (f := fun u => (u, σ)) (continuous_odds β x) (Continuous.prodMk_left σ)

/-- The average over a new spin. -/
def renew (β : ℝ) (x : Site) (G : Spin N × SpinConfiguration N → ℝ) (σ : SpinConfiguration N) : ℝ :=
  ∫ u, odds β x u σ * G (u, σ) ∂sphereLaw N

theorem continuous_renew (β : ℝ) (x : Site) {G : Spin N × SpinConfiguration N → ℝ}
    (hG : Continuous G) : Continuous (renew β x G) := by
  have h1 : Continuous fun q : SpinConfiguration N × Spin N => odds β x q.2 q.1 * G (q.2, q.1) :=
    Continuous.comp (g := fun p : Spin N × SpinConfiguration N => odds β x p.1 p.2 * G p)
      (f := fun q : SpinConfiguration N × Spin N => (q.2, q.1)) ((continuous_odds β x).mul hG)
        (continuous_snd.prodMk continuous_fst)
  have h := continuous_parametric_integral_of_continuous (μ := sphereLaw N)
    (f := fun (σ : SpinConfiguration N) u => odds β x u σ * G (u, σ)) h1 isCompact_univ
  simp only [Measure.restrict_univ] at h
  exact h

/-- One renewal of the average over a further spin. -/
theorem integral_renewal_twice (hg : IsGibbsState β ν) (x : Site)
    {G : Spin N × SpinConfiguration N → ℝ} (hG : Continuous G) :
    ∫ p, G p ∂renewal β x ν = ∫ σ, ∫ w, ∫ u, odds β x w σ * odds β x u σ * G (u, update σ x w)
      ∂sphereLaw N ∂sphereLaw N ∂ν.toMeasure := by
  have hA := continuous_renew β x hG
  have h1 : ∫ p, G p ∂renewal β x ν = ∫ σ, renew β x G σ ∂ν.toMeasure := by
    rw [integral_renewal]
    exact integral_prod_symm (fun p => odds β x p.1 p.2 * G p)
      (integrable_prod ((continuous_odds β x).mul hG))
  rw [h1, ← integral_renew hg x hA.aestronglyMeasurable, integral_renewal]
  refine (integral_prod_symm (fun p => odds β x p.1 p.2 * renew β x G (update p.2 x p.1))
    (integrable_prod ((continuous_odds β x).mul (hA.comp (continuous_replace x))))).trans ?_
  refine integral_congr_ae (Eventually.of_forall fun σ => integral_congr_ae
    (Eventually.of_forall fun w => ?_))
  simp only [renew, odds_update, ← integral_const_mul, mul_assoc]

theorem integral_swap_continuous (hg : IsGibbsState β ν) (x : Site)
    {F : Spin N × SpinConfiguration N → ℝ} (hF : Continuous F) :
    ∫ p, F (swap x p) ∂renewal β x ν = ∫ p, F p ∂renewal β x ν := by
  have h0 := integral_renewal_twice hg x (G := fun p => F (swap x p))
    (hF.comp (continuous_swap_site x))
  rw [h0, integral_renewal_twice hg x hF]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  simp only [swap, update_self, update_idem]
  have h1 : Continuous fun q : Spin N × Spin N => (q.1, update σ x q.2) :=
    continuous_fst.prodMk (continuous_const.update x continuous_snd)
  have h2 : Continuous fun q : Spin N × Spin N =>
      odds β x q.1 σ * odds β x q.2 σ * F (q.1, update σ x q.2) :=
    (((continuous_odds_left β x σ).comp continuous_fst).mul
      ((continuous_odds_left β x σ).comp continuous_snd)).mul (hF.comp h1)
  have h := integral_integral_swap (μ := sphereLaw N) (ν := sphereLaw N)
    (f := fun w u => odds β x w σ * odds β x u σ * F (w, update σ x u))
    (h2.integrable_of_hasCompactSupport (.of_compactSpace _))
  refine h.trans (integral_congr_ae (Eventually.of_forall fun w => integral_congr_ae
    (Eventually.of_forall fun u => ?_)))
  dsimp only
  rw [mul_comm (odds β x u σ)]

theorem measurePreserving_swap (hg : IsGibbsState β ν) (x : Site) :
    MeasurePreserving (swap x) (renewal β x ν) (renewal β x ν) := by
  have hc := continuous_swap_site (N := N) x
  refine ⟨hc.measurable, ?_⟩
  have := (Measure.isProbabilityMeasure_map_iff (μ := renewal β x ν)
    hc.measurable.aemeasurable).mpr inferInstance
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun G => ?_
  rw [integral_map hc.measurable.aemeasurable G.continuous.aestronglyMeasurable]
  exact integral_swap_continuous hg x G.continuous

theorem integral_swap (hg : IsGibbsState β ν) (x : Site) {F : Spin N × SpinConfiguration N → ℝ}
    (hF : Measurable F) : ∫ p, F (swap x p) ∂renewal β x ν = ∫ p, F p ∂renewal β x ν := by
  have h := measurePreserving_swap hg x
  have h1 := integral_map h.measurable.aemeasurable (f := F) (by
    rw [h.map_eq]
    exact hF.aestronglyMeasurable)
  rw [h.map_eq] at h1
  exact h1.symm

/-- The order of two real numbers as a sign. -/
def order (a b : ℝ) : ℝ := if b < a then 1 else if a < b then -1 else 0

theorem order_swap (a b : ℝ) : order b a = -order a b := by
  unfold order
  rcases lt_trichotomy a b with h | h | h
  · simp [h, not_lt.mpr h.le]
  · simp [h]
  · simp [h, not_lt.mpr h.le]

theorem abs_order_le (a b : ℝ) : |order a b| ≤ 1 := by
  unfold order
  split_ifs <;> simp

theorem measurable_order {X : Type*} [MeasurableSpace X] {f g : X → ℝ} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun z => order (f z) (g z) :=
  Measurable.ite (measurableSet_lt hg hf) measurable_const
    (Measurable.ite (measurableSet_lt hf hg) measurable_const measurable_const)

/-- The conditional mean of the order of the size of a spin and of a new spin. -/
def lean (β : ℝ) (x : Site) (A : Spin N → ℝ) (σ : SpinConfiguration N) : ℝ :=
  ∫ u, odds β x u σ * order (A (σ x)) (A u) ∂sphereLaw N

variable {A : Spin N → ℝ} {Ψ T : SpinConfiguration N → ℝ} {B : ℝ}

theorem measurable_compare (hA : Measurable A) (x : Site) : Measurable
    fun p : Spin N × SpinConfiguration N => order (A (p.2 x)) (A p.1) :=
  measurable_order (hA.comp ((measurable_pi_apply x).comp measurable_snd)) (hA.comp measurable_fst)

theorem integral_mul_lean (β : ℝ) (x : Site) (hA : Measurable A) (hΨ : Measurable Ψ)
    (hΨB : ∀ σ, |Ψ σ| ≤ B) : ∫ p, Ψ p.2 * order (A (p.2 x)) (A p.1) ∂renewal β x ν =
      ∫ σ, Ψ σ * lean β x A σ ∂ν.toMeasure := by
  have hm : Measurable fun p : Spin N × SpinConfiguration N =>
      odds β x p.1 p.2 * (Ψ p.2 * order (A (p.2 x)) (A p.1)) :=
    (continuous_odds β x).measurable.mul ((hΨ.comp measurable_snd).mul (measurable_compare hA x))
  rw [integral_renewal]
  refine (integral_prod_symm (fun p => odds β x p.1 p.2 * (Ψ p.2 * order (A (p.2 x)) (A p.1)))
    (Integrable.of_bound hm.aestronglyMeasurable (Real.exp (12 * |β|) * B)
      (Eventually.of_forall fun p => ?_))).trans ?_
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (odds_pos β x p.1 p.2), abs_mul]
    exact mul_le_mul (odds_le β x p.1 p.2) ((mul_le_of_le_one_right (abs_nonneg _)
      (abs_order_le _ _)).trans (hΨB _)) (by positivity) (Real.exp_pos _).le
  · refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    simp only [lean, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun u => by ring)

theorem integral_change_le (hg : IsGibbsState β ν) (hA : Measurable A) (hΨ : Measurable Ψ)
    (hT : Measurable T) (hΨB : ∀ σ, |Ψ σ| ≤ B) (hTB : ∀ σ, |T σ| ≤ B) (hT0 : ∀ σ, 0 ≤ T σ)
    (he : ∀ σ u, A u = A (σ x) → Ψ (update σ x u) = Ψ σ)
    (hd : ∀ σ u, A u ≤ A (σ x) → Ψ σ - Ψ (update σ x u) ≤ T σ) :
    ∫ p, |Ψ (update p.2 x p.1) - Ψ p.2| ∂renewal β x ν ≤
      4 * ∫ σ, T σ ∂ν.toMeasure + 2 * |∫ σ, Ψ σ * lean β x A σ ∂ν.toMeasure| := by
  let P := renewal β x ν
  let s (p : Spin N × SpinConfiguration N) := order (A (p.2 x)) (A p.1)
  have hr : Measurable fun p : Spin N × SpinConfiguration N => update p.2 x p.1 :=
    (continuous_replace x).measurable
  have hs : Measurable s := measurable_compare hA x
  have hb {F : Spin N × SpinConfiguration N → ℝ} (hF : Measurable F) {c : ℝ} (h : ∀ p, |F p| ≤ c) :
      Integrable F P := Integrable.of_bound hF.aestronglyMeasurable c (Eventually.of_forall h)
  have i1 : Integrable (fun p => T p.2) P := hb (hT.comp measurable_snd) fun p => hTB _
  have i2 : Integrable (fun p => T (update p.2 x p.1)) P := hb (hT.comp hr) fun p => hTB _
  have hmul {f : SpinConfiguration N} (p : Spin N × SpinConfiguration N) : |Ψ f * s p| ≤ B := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_order_le _ _)).trans (hΨB f)
  have i3 : Integrable (fun p => Ψ p.2 * s p) P :=
    hb ((hΨ.comp measurable_snd).mul hs) fun p => hmul p
  have i4 : Integrable (fun p => Ψ (update p.2 x p.1) * s p) P :=
    hb ((hΨ.comp hr).mul hs) fun p => hmul p
  have h1 (p : Spin N × SpinConfiguration N) : |Ψ (update p.2 x p.1) - Ψ p.2| ≤
      2 * (T p.2 + T (update p.2 x p.1)) - (Ψ p.2 * s p - Ψ (update p.2 x p.1) * s p) := by
    have t1 := hT0 p.2
    have t2 := hT0 (update p.2 x p.1)
    rcases lt_trichotomy (A p.1) (A (p.2 x)) with h | h | h
    · have e : s p = 1 := by simp [s, order, h]
      have h2 := hd p.2 p.1 h.le
      rw [e, abs_le]
      constructor <;> linarith
    · have e : s p = 0 := by simp [s, order, h]
      rw [he p.2 p.1 h, e, sub_self, abs_zero]
      linarith
    · have e : s p = -1 := by simp [s, order, h, not_lt.mpr h.le]
      have h2 := hd (update p.2 x p.1) (p.2 x) (by rw [update_self]; exact h.le)
      rw [update_idem, update_eq_self] at h2
      rw [e, abs_le]
      constructor <;> linarith
  have h2 : ∫ p, T p.2 ∂P = ∫ σ, T σ ∂ν.toMeasure := integral_keep β x hT.aestronglyMeasurable
  have h3 : ∫ p, T (update p.2 x p.1) ∂P = ∫ σ, T σ ∂ν.toMeasure :=
    integral_renew hg x hT.aestronglyMeasurable
  have h4 : ∫ p, Ψ p.2 * s p ∂P = ∫ σ, Ψ σ * lean β x A σ ∂ν.toMeasure :=
    integral_mul_lean β x hA hΨ hΨB
  have h5 : ∫ p, Ψ (update p.2 x p.1) * s p ∂P = -∫ σ, Ψ σ * lean β x A σ ∂ν.toMeasure := by
    have h6 : ∫ p, Ψ (swap x p).2 * s (swap x p) ∂P = ∫ p, Ψ p.2 * s p ∂P :=
      integral_swap hg x (F := fun p => Ψ p.2 * s p) ((hΨ.comp measurable_snd).mul hs)
    rw [← h4, ← h6, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [swap, s, update_self]
    rw [order_swap (A (p.2 x)) (A p.1)]
    ring
  have i5 := ((i1.add i2).const_mul 2).sub (i3.sub i4)
  have i6 : Integrable (fun p => |Ψ (update p.2 x p.1) - Ψ p.2|) P :=
    ((hb (hΨ.comp hr) fun p => hΨB _).sub (hb (hΨ.comp measurable_snd) fun p => hΨB _)).abs
  have h6 := integral_mono i6 i5 h1
  refine h6.trans ?_
  have e1 : ∫ p, (2 * (T p.2 + T (update p.2 x p.1)) -
      (Ψ p.2 * s p - Ψ (update p.2 x p.1) * s p)) ∂P =
        ∫ p, 2 * (T p.2 + T (update p.2 x p.1)) ∂P -
          ∫ p, (Ψ p.2 * s p - Ψ (update p.2 x p.1) * s p) ∂P :=
    integral_sub ((i1.add i2).const_mul 2) (i3.sub i4)
  have e2 : ∫ p, (T p.2 + T (update p.2 x p.1)) ∂P =
      ∫ p, T p.2 ∂P + ∫ p, T (update p.2 x p.1) ∂P := integral_add i1 i2
  change ∫ p, (2 * (T p.2 + T (update p.2 x p.1)) -
      (Ψ p.2 * s p - Ψ (update p.2 x p.1) * s p)) ∂P ≤ _
  rw [e1, integral_const_mul, e2, integral_sub i3 i4, h2, h3, h4, h5]
  have := neg_abs_le (∫ σ, Ψ σ * lean β x A σ ∂ν.toMeasure)
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple
end
