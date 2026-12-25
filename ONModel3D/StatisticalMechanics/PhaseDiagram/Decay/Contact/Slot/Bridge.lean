module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Slot.Weight
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path.Value

/-! Integrals over the law of one bridge as sums over the chains between the sites of the
window. Almost every table which is left by a chain is strictly positive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Slot

open Filter MeasureTheory Function
open QuantumFieldTheory.SpinField.NonGaussian
open _root_.QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path
  (Inside Good carry carry_step rest rest_eq vanish trace trace_inside half)
open scoped ENNReal

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {N : ℕ+}

/-- A chain which starts from a positive table leaves a positive table. -/
theorem trace_pos (g : Bridge.Graph V E) (a b : V) : ∀ᵐ r ∂trace g a b 1, ∀ x, 0 < r x := by
  let A : Set (V → ℝ) := {q | ∃ x, q x ≤ 0}
  have hA : MeasurableSet A := by
    have : A = ⋃ x, {q : V → ℝ | q x ≤ 0} := by ext q; simp [A]
    rw [this]
    exact .iUnion fun x => measurableSet_le (measurable_pi_apply x) measurable_const
  let φ : (V → ℝ) → ℂ := A.indicator fun _ => 1
  have hφ : Good φ := ⟨measurable_const.indicator hA, 1, fun q _ => by
    simp only [φ, Set.indicator]; split_ifs <;> simp⟩
  let D (a : V) (q : V → ℝ) : ℂ := Aᶜ.indicator (carry g a b φ) q
  have hD (a : V) : Good (D a) := by
    obtain ⟨hm, M, hM⟩ := hφ.carry g a b
    refine ⟨hm.indicator hA.compl, M, fun q hq => ?_⟩
    simp only [D, Set.indicator]
    split_ifs
    · exact hM q hq
    · rw [norm_zero]; exact (norm_nonneg _).trans (hM q hq)
  have hout {q : V → ℝ} (h : q ∈ A) (a : V) : D a q = 0 :=
    Set.indicator_of_notMem (fun h' : q ∈ Aᶜ => h' h) _
  have hin {q : V → ℝ} (h : q ∉ A) (a : V) : D a q = carry g a b φ q :=
    Set.indicator_of_mem h _
  have heq (a : V) (q : V → ℝ) (hq : Inside q) :
      D a q = ∑ c, (g.jump a c : ℂ) * rest a (D c) q := by
    by_cases h : q ∈ A
    · rw [hout h]
      refine (Finset.sum_eq_zero fun c _ => ?_).symm
      rw [rest_eq a hq (hD c), setIntegral_eq_zero_of_forall_eq_zero, mul_zero]
      intro t ht
      obtain ⟨x, hx⟩ := h
      refine hout ⟨x, ?_⟩ c
      rcases eq_or_ne x a with rfl | hxa
      · exact absurd (ht.1.trans ht.2) (not_lt.mpr hx)
      · rwa [update_of_ne hxa]
    · have hu (t : ℝ) (ht : t ∈ Set.Ioo 0 (q a)) : update q a t ∉ A := by
        rintro ⟨x, hx⟩
        rcases eq_or_ne x a with rfl | hxa
        · rw [update_self] at hx; exact absurd ht.1 (not_lt.mpr hx)
        · rw [update_of_ne hxa] at hx; exact h ⟨x, hx⟩
      rw [hin h, carry_step g a b hq hφ]
      have h1 : rest a φ q = 0 := by
        rw [rest_eq a hq hφ]
        exact setIntegral_eq_zero_of_forall_eq_zero fun t ht => Set.indicator_of_notMem (hu t ht) _
      rw [h1, ite_self, zero_add]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [rest_eq a hq (hφ.carry g c b), rest_eq a hq (hD c)]
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioo fun t ht => (hin (hu t ht) c).symm
  have h1 : Inside (1 : V → ℝ) := ⟨fun _ => zero_le_one, le_rfl⟩
  have h1A : (1 : V → ℝ) ∉ A := by rintro ⟨x, hx⟩; exact absurd hx (by simp)
  have h0 := vanish g hD heq a h1
  rw [hin h1A, carry, integral_indicator hA] at h0
  simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, Set.univ_inter] at h0
  have h2 : (trace g a b 1).real A = 0 := by simpa using h0
  have h3 : trace g a b 1 A = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h2
  rw [ae_iff]
  convert h3 using 2
  ext q
  simp [A]

variable (g : Bridge.Graph V E) (i : Fin N) (S : Finset V) (f : V → ℝ)

omit [DecidableEq V] in
theorem weight_real (t : ℝ) (q : V → ℝ) : 0 ≤ q → 0 ≤ Path.weight g i S f t q := fun hq =>
  mul_nonneg (Finset.prod_nonneg fun x _ => Real.rpow_nonneg (hq x) _)
    (integral_nonneg fun _ => (Real.exp_pos _).le)

omit [Fintype V] [DecidableEq V] in
theorem continuous_field (t : ℝ) (q : V → ℝ) : Continuous fun σ : V → Spin N =>
    LayerBridge.Capacity.exchange g.left g.right (g.weaken q) σ +
      t * √2 * ∑ x ∈ S, f x * (√(q x) * (σ x).val i) := by
  have h3 (x : V) : Continuous fun σ : V → Spin N => (σ x).val :=
    continuous_subtypeVal.comp (continuous_apply x)
  have h2 (x : V) : Continuous fun σ : V → Spin N => (σ x).val i :=
    (EuclideanSpace.proj i).continuous.comp (h3 x)
  exact (continuous_finsetSum _ fun e _ => continuous_const.mul ((h3 _).inner (h3 _))).add
    (continuous_const.mul (continuous_finsetSum _ fun x _ =>
      continuous_const.mul (continuous_const.mul (h2 x))))

omit [DecidableEq V] in
theorem weight_pos (t : ℝ) {q : V → ℝ} (hq : ∀ x, 0 < q x) : 0 < Path.weight g i S f t q :=
  mul_pos (Finset.prod_pos fun x _ => Real.rpow_pos_of_pos (hq x) _) (integral_exp_pos
    ((continuous_field g i S f t q).rexp.integrable_of_hasCompactSupport (.of_compactSpace _)))

omit [DecidableEq V] in
theorem continuous_weight (hN : 2 ≤ N.val) (t : ℝ) : Continuous (Path.weight g i S f t) := by
  let G (ξ : Path.Field V N) : ℂ := Complex.exp ((t * √2 * ∑ x ∈ S, f x * (ξ x) i : ℝ) : ℂ)
  have hG : Continuous G := by
    refine Complex.continuous_exp.comp (Complex.continuous_ofReal.comp (continuous_const.mul
      (continuous_finsetSum _ fun x _ => continuous_const.mul ?_)))
    exact (EuclideanSpace.proj i).continuous.comp (continuous_apply x)
  have h1 (q : V → ℝ) : Path.weight g i S f t q = (Path.value g G q).re := by
    have h2 (σ : V → Spin N) : G (Path.spread' q σ) * Complex.exp (Path.action g (Path.spread' q σ)) =
        ((Real.exp (LayerBridge.Capacity.exchange g.left g.right (g.weaken q) σ +
          t * √2 * ∑ x ∈ S, f x * (√(q x) * (σ x).val i)) : ℝ) : ℂ) := by
      simp only [G]
      rw [← Complex.exp_add, Complex.ofReal_exp, ← Complex.ofReal_add]
      congr 2
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun e _ => ?_
      have h3 (x : V) : Path.spread' q σ x = √(q x) • (σ x).val := rfl
      rw [h3, h3, real_inner_smul_left, real_inner_smul_right, Bridge.Graph.weaken]
      ring
    simp only [Path.value, h2]
    rw [integral_complex_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
    rfl
  rw [show Path.weight g i S f t = fun q => (Path.value g G q).re from funext h1]
  exact Complex.continuous_re.comp (Path.continuous_value hN g hG)

omit [DecidableEq V] in
theorem exists_weight_le (hN : 2 ≤ N.val) (t : ℝ) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ q, Inside q → |Path.weight g i S f t q| ≤ W := by
  obtain ⟨W, hW⟩ := (isCompact_Icc (a := (0 : V → ℝ)) (b := 1)).exists_bound_of_continuousOn
    (continuous_weight g i S f hN t).continuousOn
  exact ⟨|W|, abs_nonneg _, fun q hq => (hW q ⟨hq.1, hq.2⟩).trans (le_abs_self _)⟩

/-- Bounded readings are integrable over the chains. -/
theorem integrable_chain (a b : V) {φ : (V → ℝ) → ℝ} (hφ : Measurable φ) {M : ℝ}
    (hM : ∀ q, Inside q → |φ q| ≤ M) : Integrable φ (trace g a b 1) :=
  Integrable.of_bound hφ.aestronglyMeasurable M ((trace_inside g a b 1).mono fun q hq => hM q hq.1)

/-- The integral of a bounded reading over the law of one bridge. -/
theorem integral_bridge (hN : 2 ≤ N.val) (hf : ∀ x, 0 ≤ f x) {φ : (V → ℝ) → ℝ}
    (hφ : Measurable φ) {M : ℝ} (hM : ∀ q, Inside q → |φ q| ≤ M) :
    Integrable φ (Path.bridge g i S f) ∧ ∫ q, φ q ∂Path.bridge g i S f =
      (Path.weight g i S f 0 1)⁻¹ * ∑ a ∈ S, ∑ b ∈ S, f a * f b *
        ∫ q, Path.weight g i S f 0 q * φ q ∂trace g a b 1 := by
  have hw := (continuous_weight g i S f hN 0).measurable
  obtain ⟨W, hW0, hW⟩ := exists_weight_le g i S f hN 0
  have hw1 : 0 < Path.weight g i S f 0 1 := weight_pos g i S f 0 fun _ => zero_lt_one
  have hd : Measurable fun q => ENNReal.ofReal (Path.weight g i S f 0 q) := hw.ennreal_ofReal
  have hreal (a b : V) : (fun q => (ENNReal.ofReal (Path.weight g i S f 0 q)).toReal • φ q)
      =ᵐ[trace g a b 1] fun q => Path.weight g i S f 0 q * φ q :=
    (trace_inside g a b 1).mono fun q hq => by
      simp only [smul_eq_mul]
      rw [ENNReal.toReal_ofReal (weight_real g i S f 0 q hq.1.1)]
  have hprod (a b : V) : Integrable (fun q => Path.weight g i S f 0 q * φ q) (trace g a b 1) :=
    integrable_chain g a b (hw.mul hφ) (M := W * |M|) fun q hq => by
      rw [abs_mul]
      exact mul_le_mul (hW q hq) ((hM q hq).trans (le_abs_self _)) (abs_nonneg _) hW0
  have hint (a b : V) : Integrable φ ((trace g a b 1).withDensity fun q =>
      ENNReal.ofReal (Path.weight g i S f 0 q)) := by
    rw [integrable_withDensity_iff_integrable_smul' hd (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    exact (hprod a b).congr (hreal a b).symm
  have hint' (a b : V) := (hint a b).smul_measure
    (c := ENNReal.ofReal (f a * f b / Path.weight g i S f 0 1)) ENNReal.ofReal_ne_top
  have hrow (a : V) := integrable_finsetSum_measure.mpr fun b (_ : b ∈ S) => hint' a b
  refine ⟨integrable_finsetSum_measure.mpr fun a _ => hrow a, ?_⟩
  rw [Path.bridge, integral_finsetSum_measure fun a _ => hrow a, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum_measure fun b _ => hint' a b, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_smul_measure, integral_withDensity_eq_integral_toReal_smul hd
    (.of_forall fun _ => ENNReal.ofReal_lt_top), integral_congr_ae (hreal a b),
    ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (hf a) (hf b)) hw1.le), smul_eq_mul]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Slot
