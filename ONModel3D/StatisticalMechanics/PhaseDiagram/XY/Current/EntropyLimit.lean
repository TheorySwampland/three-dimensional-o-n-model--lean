module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Entropy
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropySum

/-! Compare the boundary cost of a box to the number of disjoint copies
of one window. Vanishing cost per copy identifies the conditional law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current

open Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal Topology

variable {W Y : Type*} [MeasurableSpace W] [MeasurableSpace Y]

/-- Read the common exterior and the disjoint interiors from the box.
The readout need not retain every box variable. -/
theorem mul_localKL_le_boundary {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [Countable Ω] [MeasurableSingletonClass Ω] [Countable X] [MeasurableSingletonClass X]
    [Countable Y] [MeasurableSingletonClass Y] [Nonempty Y]
    {n : ℕ} (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (d : Ω → X × (Fin n → Y)) (K : Kernel W Y) [IsMarkovKernel K] (g : Fin n → X → W)
    (R : Measure (W × Y)) {C : ℝ} {b : Ω → ℕ}
    (hb : Integrable (fun a => (b a : ℝ)) P)
    (h : ∀ a, P.real {a} ≤ Real.exp C * 2 ^ b a * Q.real {a})
    (hq : ∀ x y, (Q.map d) {(x,y)} = (Q.map d).fst {x} * ∏ i, K (g i x) {y i})
    (hr : ∀ i, P.map (fun a => (g i (d a).1,(d a).2 i)) = R) :
    (n : ℝ≥0∞) * localKL R K ≤ ENNReal.ofReal (C + (∫ a, (b a : ℝ) ∂P) * Real.log 2) := by
  have hd := measurable_of_countable d
  refine le_trans (mul_localKL_le (P.map d) (Q.map d) K g R hq ?_)
    ((klDiv_map_le P Q hd).trans (klDiv_le_boundary hb h))
  intro i
  rw [Measure.map_map (measurable_of_countable _) hd]
  exact hr i

/-- The number of copies may depend on the box. Only eventual positivity
and decay of the upper bound divided by the number of copies are used. -/
theorem localKL_eq_zero_of_boundary {ι : Type*} {l : Filter ι} [l.NeBot]
    {R : Measure (W × Y)} {K : Kernel W Y} {n : ι → ℕ} {u : ι → ℝ}
    (hn : ∀ᶠ i in l, 0 < n i)
    (h : ∀ᶠ i in l, (n i : ℝ≥0∞) * localKL R K ≤ ENNReal.ofReal (u i))
    (hu : Tendsto (fun i => u i / (n i : ℝ)) l (𝓝 0)) :
    localKL R K = 0 := by
  have ht := ENNReal.tendsto_ofReal hu
  rw [ENNReal.ofReal_zero] at ht
  refine le_antisymm (ge_of_tendsto ht ?_) bot_le
  filter_upwards [hn,h] with i hi he
  rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hi),ENNReal.ofReal_natCast,
    ENNReal.le_div_iff_mul_le (.inl (Nat.cast_ne_zero.mpr hi.ne')) (.inl (ENNReal.natCast_ne_top _)),
    mul_comm]
  exact he

/-- On almost every exterior, every interior with positive conditional
mass lies in the full-measure event. Countability allows all replacements
to be considered at once. -/
theorem ae_replacement_of_localKL_eq_zero [Countable Y] {P : Measure (W × Y)}
    [IsFiniteMeasure P] {K : Kernel W Y} [IsMarkovKernel K] (h : localKL P K = 0)
    {A : W × Y → Prop} (ha : ∀ᵐ p ∂P, A p) :
    ∀ᵐ p ∂P, ∀ y, K p.1 {y} ≠ 0 → A (p.1,y) := by
  have hp : ∀ᵐ w ∂P.fst, ∀ᵐ y ∂K w, A (w,y) := by
    apply Measure.ae_ae_of_ae_compProd (p := A)
    rwa [← (localKL_eq_zero_iff P K).mp h]
  have he : ∀ᵐ w ∂P.fst, ∀ y, K w {y} ≠ 0 → A (w,y) :=
    hp.mono fun _ hw => ae_iff_of_countable.mp hw
  exact ae_of_ae_map (μ := P) (f := Prod.fst) measurable_fst.aemeasurable he

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current
end
