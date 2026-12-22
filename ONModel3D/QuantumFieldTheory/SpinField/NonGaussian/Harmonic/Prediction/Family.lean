module

public import MaximalCorrelation.LongScale

/-! The six separated reflection readings of a family closed under lattice symmetries. The near bound is imposed on the separated readings themselves. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction

open MeasureTheory ProbabilityTheory QFTInfra.LatticeMaximalCorrelation
open Normal (axis diag)
open scoped Topology
variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
    [IsProbabilityMeasure μ] {F G H : Configuration S → ℝ} {n : Normal}
    {a b x y z : QFTInfra.LatticeMaximalCorrelation.Site}
    {d r l J t N D : ℕ} {i j k : Fin 3} {M C K : ℝ}
    {X : QFTInfra.LatticeMaximalCorrelation.Site → (Configuration S → ℝ) → Prop}

inductive Direction : Normal → Prop
  | coordinate (i : Fin 3) : Direction (axis i)
  | diagonal (i j : Fin 3) (h : i ≠ j) : Direction (diag i j h 1 (Or.inl rfl))

structure Family (μ : Measure (Configuration S)) (r : ℕ)
    (X : Site → (Configuration S → ℝ) → Prop) : Prop where
  reflection : IsReflectionPositiveState μ
  localize : ∀ {x F}, X x F → IsLocalL2 μ (Metric.closedBall x r) F
  bound : ∀ {x F}, X x F → variance F μ ≤ 1
  move : ∀ {x F}, X x F → ∀ a, X (a+x) (shift a F)
  mirror : ∀ {x F}, X x F → ∀ {n : Normal}, Direction n → ∀ d, X (n.mirror d x) (n.reflect d F)

def Cap (μ : Measure (Configuration S)) (X : Site → (Configuration S → ℝ) → Prop)
    (d : ℕ) (M : ℝ) :=
  ∀ i F, X 0 F → (axis i).reflectedCov μ d F ≤ M

omit [IsProbabilityMeasure μ] in
theorem Family.reverse (h : Family μ r X) (hF : X 0 F) (i : Fin 3) :
    X 0 ((axis i).reflect 0 F) := by
  simpa only [Normal.mirror_zero,map_zero,zero_smul,sub_zero] using
    h.mirror hF (.coordinate i) 0

omit [IsProbabilityMeasure μ] in
theorem Family.normalize (h : Family μ r X) (hF : X x F) : X 0 (shift (-x) F) := by
  simpa using h.move hF (-x)

theorem Family.cap_raw (h : Family μ r X) (hd : 0 < d) :
    Cap μ X d (300 * (1+(r:ℝ)) / d) :=
  fun i F hF => (long_axial_bound h.reflection r d hd i F (h.localize hF)).trans
    (mul_le_of_le_one_right (by positivity) (h.bound hF))

omit [IsProbabilityMeasure μ] in
theorem Cap.mono (hc : Cap μ X d M) (hm : M ≤ C) : Cap μ X d C :=
  fun i F hF => (hc i F hF).trans hm

theorem Cap.positive (hc : Cap μ X d M) (h : Family μ r X)
    (hd : 2*r ≤ d) (hF : X 0 F) (i : Fin 3) {u : ℤ} (hu : (d:ℤ) ≤ u) :
    (axis i).reflectedCov μ u F ∈ Set.Icc 0 M := by
  have hs := (h.localize hF).slab (axis i) hd
  exact ⟨hs.lower_nonneg h.reflection hu,
    ((axis i).reflectedCov_antitone h.reflection hs le_rfl hu).trans (hc i F hF)⟩

theorem Cap.translated (hc : Cap μ X d M) (h : Family μ r X)
    (hd : 2*r ≤ d) (hF : X x F) (i : Fin 3) {u : ℤ}
    (hu : (d:ℤ) ≤ |u - (axis i).ht x|) :
    (axis i).reflectedCov μ u F ∈ Set.Icc 0 M := by
  have h₁ := h.normalize hF
  have h₂ : (axis i).reflectedCov μ (u-(axis i).ht x) (shift (-x) F) ∈ Set.Icc 0 M := by
    rcases le_total 0 (u-(axis i).ht x) with ht|ht
    · rw [abs_of_nonneg ht] at hu
      exact hc.positive h hd h₁ i hu
    rw [abs_of_nonpos ht] at hu
    have hh := hc.positive h hd (h.reverse h₁ i) i hu
    rwa [Normal.reflectedCov_reflect_zero _ h.reflection _ (h.localize h₁).memLp,neg_neg] at hh
  rwa [Normal.reflectedCov_shift _ h.reflection _ _ (h.localize hF).memLp,
    map_neg,sub_neg_eq_add,sub_add_cancel] at h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction
end
