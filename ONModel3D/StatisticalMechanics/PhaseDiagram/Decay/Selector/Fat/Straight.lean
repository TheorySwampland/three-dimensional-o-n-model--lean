module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Full

/-! The paths through all marks for thin tubes and fine cells, with one bound for all labels
and all outer potentials, the second formula of lemma four of decay-vanish.md, section five. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat

open Finset MeasureTheory Filter
open Mass (Space chain sided tours)
open scoped Classical ENNReal Topology

variable {V ι : Type} [LinearOrder ι]

/-- The potential varies little in the tubes around the label. -/
def Flat (ω : ℝ) (g : ℕ) (q : ι → ℕ) (x₀ : Cell) (F : Space → ℝ≥0∞) (y : Space) : Prop :=
  F y ≠ 0 ∧ ∀ i, ∀ u ∈ stick g (q i) x₀, F y * ENNReal.ofReal (1 - ω) ≤ F u ∧
    F u ≤ F y * ENNReal.ofReal (1 + ω)

/-- The chains for all labels with thin tubes and flat potentials. -/
theorem total_uniform (h : ℕ) (s : V → ι) (S : Finset V) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ a₀ : ℕ, 1 ≤ a₀ ∧ ∃ ω₀ : ℝ, 0 < ω₀ ∧ ω₀ ≤ 1 ∧ ∀ t : Label ι h, a₀ ≤ t.a → t.ω = ω₀ →
      total t s S ≤ (sided s S + ε) * (t.F t.y * t.F' t.y) ∧
        sided s S * (t.F t.y * t.F' t.y) ≤ total t s S + ε * (t.F t.y * t.F' t.y) := by
  have h1 := (ENNReal.tendsto_nhds (ENNReal.natCast_ne_top _)).mp (total_tendsto (h := h) s S) ε
    (pos_iff_ne_zero.mpr hε)
  obtain ⟨pa, hpa, pb, hpb, hp⟩ := eventually_prod_iff.mp (eventually_comap.mp h1)
  obtain ⟨a₀, ha₀⟩ := (hpa.and (eventually_ge_atTop 1)).exists_forall_of_atTop
  obtain ⟨ω₀, hω₀, h0, h01⟩ := ((hpb.filter_mono nhdsWithin_le_nhds).and
    (Ioc_mem_nhdsGT (zero_lt_one' ℝ))).exists
  refine ⟨a₀, (ha₀ a₀ le_rfl).2, ω₀, h0, h01, fun t hta htω => ?_⟩
  obtain ⟨h2, h3⟩ := hp (ha₀ t.a hta).1 hω₀ t (by rw [htω])
  have h4 : t.F t.y * t.F' t.y ≠ 0 := mul_ne_zero t.finite.1 t.finite.2.2.1
  have h5 : t.F t.y * t.F' t.y ≠ ∞ := ENNReal.mul_ne_top t.finite.2.1 t.finite.2.2.2
  refine ⟨(ENNReal.div_le_iff h4 h5).mp h3, ?_⟩
  rw [tsub_le_iff_right] at h2
  calc _ ≤ (total t s S / (t.F t.y * t.F' t.y) + ε) * (t.F t.y * t.F' t.y) := mul_le_mul_left h2 _
    _ = _ := by rw [add_mul, ENNReal.div_mul_cancel h4 h5]

variable [Fintype V] {h : ℕ} {s : V → ι} {r : V}

omit [LinearOrder ι] in
/-- The error of the avoided cells. -/
theorem slack_small (q : ι → ℕ) (s : V → ι) (r : V) {M M' e ε : ℝ≥0∞} (hM : M ≠ ∞) (hM' : M' ≠ ∞)
    (he : e ≠ ∞) (hε : ε ≠ 0) : ∃ η : ℝ≥0∞, orders r * (2 * Fintype.card V *
      (η * ((1 + e) ^ (2 * Fintype.card V) * (M * M')))) ≤ ε ∧ ∀ᶠ g in atTop, (∀ i, 2 * q i ≤ g) →
        ∀ x₀ v, ∀ E : Finset Cell, E.card ≤ Fintype.card V → ∀ y, rate q s v *
          ∫⁻ u in hole g (q (s v)) x₀ E, ENNReal.ofReal (‖y - u‖⁻¹) ≤ η := by
  have hK : (orders r : ℝ≥0∞) * (2 * Fintype.card V * ((1 + e) ^ (2 * Fintype.card V) * (M * M'))) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top _)) (ENNReal.mul_ne_top (ENNReal.pow_ne_top
        (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, he⟩)) (ENNReal.mul_ne_top hM hM')))
  obtain ⟨η, hη, h1⟩ := ENNReal.exists_nnreal_pos_mul_lt hK hε
  have hR : ∑ v, rate q s v ≠ ∞ := ENNReal.sum_ne_top.mpr fun v _ => ENNReal.ofReal_ne_top
  obtain ⟨θ, hθ, h2⟩ := ENNReal.exists_nnreal_pos_mul_lt hR
    (ENNReal.coe_ne_zero.mpr (ne_of_gt hη) : (η : ℝ≥0∞) ≠ 0)
  refine ⟨η, (le_of_eq (by ring)).trans h1.le, ?_⟩
  filter_upwards [hole_small (Fintype.card V) (NNReal.coe_pos.mpr hθ)] with g hg hq x₀ v E hE y
  refine (mul_le_mul_right (hg (q (s v)) (hq _) x₀ E hE y) _).trans ?_
  rw [ENNReal.ofReal_coe_nnreal, mul_comm]
  exact (mul_le_mul_right (single_le_sum (fun _ _ => zero_le) (mem_univ v)) _).trans h2.le

/-- The sum of the weights of the paths through all marks. -/
def crossings (g : ℕ) (q : ι → ℕ) (s : V → ι) (r : V) (x₀ : Cell) (F F' : Space → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ z ∈ spots g (fun v => q (s v)) r x₀, if Apart z then (∏ v ∈ univ.erase r, rate q s v) *
    ∑ l ∈ tours (Fintype.card V) univ, passage g F F' (l.map z) else 0

/-- The paths through all marks. -/
theorem crossings_near [Finite ι] (h : ℕ) (s : V → ι) (r : V) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ a₀ : ℕ, 1 ≤ a₀ ∧ ∃ ω₀ : ℝ, 0 < ω₀ ∧ ω₀ ≤ 1 ∧ ∀ q : ι → ℕ, (∀ i, a₀ ≤ q i) → Spaced h q →
      ∀ M M' : ℝ≥0∞, M ≠ ∞ → M' ≠ ∞ → ∀ᶠ g in atTop, ∀ (x₀ : Cell) (F F' : Space → ℝ≥0∞),
        Measurable F → Measurable F' → (∀ u, F u ≤ M) → (∀ u, F' u ≤ M') →
        (∀ y ∈ room g x₀, Deep h g q x₀ y ∧ Flat ω₀ g q x₀ F y ∧ Flat ω₀ g q x₀ F' y) →
        crossings g q s r x₀ F F' ≤ (sided s (univ.erase r) + ε) * passage g F F' [x₀] ∧
          sided s (univ.erase r) * passage g F F' [x₀] ≤ crossings g q s r x₀ F F' +
            ε * passage g F F' [x₀] + ε * volume (room g x₀) := by
  obtain ⟨a₀, ha₀, ω₀, h0, h1, H⟩ := total_uniform h s (univ.erase r) hε
  refine ⟨a₀, ha₀, ω₀, h0, h1, fun q hq hs M M' hM hM' => ?_⟩
  obtain ⟨η, hη, hη'⟩ := slack_small q s r hM hM' (e := ENNReal.ofReal
    (Mass.fault ((1 / 2) ^ h) (Fintype.card V) (a₀ * Real.log 2))) ENNReal.ofReal_ne_top hε
  have hfine : ∀ᶠ g in atTop, ∀ i, 2 * q i ≤ g :=
    eventually_all.mpr fun i => eventually_ge_atTop _
  filter_upwards [hη', hfine] with g hg hgq x₀ F F' hF hF' hFM hFM' hy
  let t (y : Space) (hr : y ∈ room g x₀) : Label ι h := {
    g := g, q := q, x₀ := x₀, y := y, F := F, F' := F', a := a₀, ω := ω₀
    fine := hgq, spaced := hs, deep := (hy y hr).1, a_le := ⟨ha₀, hq⟩, ω_mem := ⟨h0.le, h1⟩
    finite := ⟨(hy y hr).2.1.1, ne_top_of_le_ne_top hM (hFM y), (hy y hr).2.2.1,
      ne_top_of_le_ne_top hM' (hFM' y)⟩
    measurable := ⟨hF, hF'⟩, flat := (hy y hr).2.1.2, flat' := (hy y hr).2.2.2 }
  have hpass : passage g F F' [x₀] = ∫⁻ y, ENNReal.ofReal (bump g x₀ y) * (F y * F' y) := rfl
  have hm : Measurable fun y => ENNReal.ofReal (bump g x₀ y) * (F y * F' y) :=
    (measurable_bump g x₀).mul (hF.mul hF')
  have hoff {y : Space} (hr : y ∉ room g x₀) : ENNReal.ofReal (bump g x₀ y) = 0 := by
    have : bump g x₀ y = 0 := by
      by_contra hn
      exact hr (bump_room hn)
    rw [this, ENNReal.ofReal_zero]
  rw [crossings, sum_passage hF hF', hpass]
  constructor
  · rw [← lintegral_const_mul _ hm]
    refine lintegral_mono fun y => ?_
    dsimp only
    by_cases hr : y ∈ room g x₀
    · refine (mul_le_mul_right ((full_le (t y hr)).trans (H (t y hr) le_rfl rfl).1) _).trans_eq ?_
      dsimp only [t]
      ring
    · rw [hoff hr, zero_mul]; exact zero_le
  · have h2 (y : Space) : sided s (univ.erase r) * (ENNReal.ofReal (bump g x₀ y) * (F y * F' y)) ≤
        ENNReal.ofReal (bump g x₀ y) * full g q s r x₀ F F' y +
          (ε * (ENNReal.ofReal (bump g x₀ y) * (F y * F' y)) +
            (room g x₀).indicator (fun _ => ε) y) := by
      by_cases hr : y ∈ room g x₀
      · rw [Set.indicator_of_mem hr]
        have h3 := (H (t y hr) le_rfl rfl).2.trans (add_le_add_left ((full_ge (t y hr) hFM hFM'
          ((t y hr).nest (Fintype.card V)).upper (hg hgq x₀)).trans (add_le_add_right hη _)) _)
        dsimp only [t] at h3
        have h4 : ENNReal.ofReal (bump g x₀ y) ≤ 1 := by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (bump_le_one g x₀ y)
        calc _ = ENNReal.ofReal (bump g x₀ y) * (sided s (univ.erase r) * (F y * F' y)) := by ring
          _ ≤ ENNReal.ofReal (bump g x₀ y) * (full g q s r x₀ F F' y + ε + ε * (F y * F' y)) :=
            mul_le_mul_right h3 _
          _ = ENNReal.ofReal (bump g x₀ y) * full g q s r x₀ F F' y +
              (ε * (ENNReal.ofReal (bump g x₀ y) * (F y * F' y)) + ENNReal.ofReal (bump g x₀ y) * ε) := by
            ring
          _ ≤ _ := add_le_add_right (add_le_add_right (mul_le_of_le_one_left' h4) _) _
      · rw [hoff hr, zero_mul, mul_zero]; exact zero_le
    have hroom : MeasurableSet (room g x₀) := Mass.measurableSet_slab _ _
    have hm1 : Measurable fun y => ε * (ENNReal.ofReal (bump g x₀ y) * (F y * F' y)) := hm.const_mul _
    have hm2 : Measurable fun y => ε * (ENNReal.ofReal (bump g x₀ y) * (F y * F' y)) +
        (room g x₀).indicator (fun _ => ε) y := hm1.add (measurable_const.indicator hroom)
    rw [← lintegral_const_mul _ hm]
    refine (lintegral_mono h2).trans ?_
    rw [lintegral_add_right _ hm2, lintegral_add_left hm1, lintegral_const_mul _ hm, lintegral_indicator hroom,
      setLIntegral_const, add_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat
end
