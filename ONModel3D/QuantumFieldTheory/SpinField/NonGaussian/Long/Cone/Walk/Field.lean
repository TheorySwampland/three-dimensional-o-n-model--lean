module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk.Exit

/-! The potential kernels in the presence of a bounded nonnegative rate. Only the resolvent equation, the bound for the mass of the first mark and the spherical symmetry at constant rates are recorded. A constant rate gives the independent increments of a walk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk

open MeasureTheory Set Metric
open scoped ENNReal NNReal

variable {U k : Space → ℝ≥0∞} {W : (Space → ℝ≥0) → Space → Space → ℝ≥0∞}
  {v V : Space → ℝ≥0} {c : ℝ≥0} {x : Space}

/-- Bounded measurable rates. -/
def Admissible (v : Space → ℝ≥0) : Prop := Measurable v ∧ ∃ C, ∀ z, v z ≤ C

/-- The kernels `W v x y` of the paths from `x` to `y` which carry no mark of
rate `v`, in the units of the potential `U`. All identities hold for almost
every endpoint. -/
structure Field (U : Space → ℝ≥0∞) (W : (Space → ℝ≥0) → Space → Space → ℝ≥0∞) : Prop where
  base : Decreasing U
  measurable : ∀ v, Admissible v → Measurable fun p : Space × Space => W v p.1 p.2
  free : ∀ x, ∀ᵐ y, W 0 x y = U (y-x)
  resolve : ∀ v V, Admissible v → Admissible V → v ≤ V → ∀ x, ∀ᵐ y,
    W v x y = W V x y + ∫⁻ z, W V x z * (V z - v z : ℝ≥0) * W v z y
  total : ∀ v, Admissible v → ∀ x, ∫⁻ y, W v x y * v y ≤ 1
  constant : ∀ c : ℝ≥0, 0 < c → ∃ κ : ℝ → ℝ≥0∞, Measurable κ ∧
    ∀ x, ∀ᵐ y, W (fun _ => c) x y = κ ‖y-x‖

theorem admissible_const (c : ℝ≥0) : Admissible fun _ => c := ⟨measurable_const,c,fun _ => le_rfl⟩

theorem Admissible.max (h : Admissible v) (h' : Admissible V) : Admissible fun z => max (v z) (V z) := by
  obtain ⟨hm,C,hC⟩ := h
  obtain ⟨hm',D,hD⟩ := h'
  exact ⟨hm.max hm',Max.max C D,fun z => max_le_max (hC z) (hD z)⟩

theorem Field.start (h : Field U W) (hv : Admissible v) (x : Space) : Measurable (W v x) :=
  (h.measurable v hv).comp measurable_prodMk_left

/-- Integrate the resolvent equation against a function of the endpoint. -/
theorem Field.expand (h : Field U W) (hv : Admissible v) (hV : Admissible V) (hl : v ≤ V)
    (x : Space) {f : Space → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, W v x y * f y) = (∫⁻ y, W V x y * f y) +
      ∫⁻ z, W V x z * (V z - v z : ℝ≥0) * ∫⁻ y, W v z y * f y := by
  have hd : Measurable fun z => W V x z * ((V z - v z : ℝ≥0) : ℝ≥0∞) :=
    (h.start hV x).mul (hV.1.sub hv.1).coe_nnreal_ennreal
  rw [lintegral_congr_ae ((h.resolve v V hv hV hl x).mono fun y hy => congrArg (· * f y) hy)]
  simp only [add_mul]
  have hw : Measurable fun y => W V x y * f y := (h.start hV x).mul hf
  rw [lintegral_add_left hw]
  congr 1
  have hs (z : Space) : W V x z * (V z - v z : ℝ≥0) * (∫⁻ y, W v z y * f y) =
      ∫⁻ y, W V x z * (V z - v z : ℝ≥0) * (W v z y * f y) :=
    (lintegral_const_mul _ ((h.start hv z).mul hf)).symm
  have hs' (y : Space) : (∫⁻ z, W V x z * (V z - v z : ℝ≥0) * W v z y) * f y =
      ∫⁻ z, W V x z * (V z - v z : ℝ≥0) * (W v z y * f y) := by
    have hz : Measurable fun z => W V x z * (V z - v z : ℝ≥0) * W v z y :=
      hd.mul ((h.measurable v hv).comp measurable_prodMk_right)
    rw [← lintegral_mul_const _ hz]
    simp only [mul_assoc]
  simp only [hs,hs']
  exact lintegral_lintegral_swap ((hd.comp measurable_snd).mul
    (((h.measurable v hv).comp measurable_swap).mul (hf.comp measurable_fst))).aemeasurable

theorem Field.mono (h : Field U W) (hv : Admissible v) (hV : Admissible V) (hl : v ≤ V)
    (x : Space) : ∀ᵐ y, W V x y ≤ W v x y :=
  (h.resolve v V hv hV hl x).mono fun _ hy => hy ▸ le_self_add

/-- The increments at a constant rate. -/
theorem Field.step (h : Field U W) (hc : 0 < c) : ∃ k, Step U k c ∧
    ∀ x, ∀ᵐ y, W (fun _ => c) x y * c = k (y-x) := by
  obtain ⟨κ,hκ,he⟩ := h.constant c hc
  let k := fun z : Space => κ ‖z‖ * c
  have hk : Measurable k := (hκ.comp measurable_norm).mul_const _
  have hh (x : Space) : ∀ᵐ y, W (fun _ => c) x y * c = k (y-x) :=
    (he x).mono fun y hy => congrArg (· * (c:ℝ≥0∞)) hy
  refine ⟨k,⟨hk,fun y z hy => by simp only [k,hy],?_,fun t x => ?_⟩,hh⟩
  · have := h.total _ (admissible_const c) 0
    rw [lintegral_congr_ae (hh 0)] at this
    simpa only [sub_zero] using this
  have hb : Measurable ((ball (0:Space) t).indicator fun _ => (c:ℝ≥0∞)) :=
    measurable_const.indicator measurableSet_ball
  have hi (f : Space → ℝ≥0∞) : (∫⁻ y, f y * (ball (0:Space) t).indicator (fun _ => (c:ℝ≥0∞)) y) =
      ∫⁻ y in ball 0 t, f y * c := by
    rw [← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ ball (0:Space) t
    · simp only [indicator_of_mem hy]
    · simp only [indicator_of_notMem hy,mul_zero]
  have hU (z : Space) : (∫⁻ y in ball 0 t, W 0 z y * c) = c * seen U t z := by
    have hs : Measurable fun y => U (y-z) := h.base.measurable.comp (measurable_id.sub_const z)
    rw [seen,← lintegral_const_mul _ hs]
    exact lintegral_congr_ae ((ae_restrict_of_ae (h.free z)).mono fun y hy => by
      dsimp only
      rw [hy,mul_comm])
  have ht := h.expand (admissible_const 0) (admissible_const c) (fun _ => zero_le) x hb
  simp only [hi] at ht
  change (∫⁻ y in ball 0 t, W 0 x y * c) = _ + ∫⁻ z, _ * ∫⁻ y in ball 0 t, W 0 z y * c at ht
  simp only [hU,tsub_zero] at ht
  rw [ht]
  exact congrArg₂ (· + ·) (lintegral_congr_ae (ae_restrict_of_ae (hh x)))
    (lintegral_congr_ae ((hh x).mono fun z hz => congrArg (· * _) hz))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk
end
