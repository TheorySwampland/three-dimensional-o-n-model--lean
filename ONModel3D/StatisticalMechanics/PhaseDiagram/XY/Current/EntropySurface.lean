module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyLimit

/-! A boundary estimate in varying boxes identifies a single local law.
The reference kernels see only the interface, while an observed window
may contain more exterior variables than the interface. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

/-- For a window with law `R`, use copies with that same law in each box.
The expected number of boundary half-edges is bounded by `B` times the
surface size `s`. The number `n` of disjoint blocks dominates `s` in the limit. -/
theorem localKL_eq_zero_of_surface {ι W Y : Type*} {l : Filter ι} [l.NeBot]
    {Ω X : ι → Type*} [∀ i, MeasurableSpace (Ω i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, Countable (Ω i)] [∀ i, MeasurableSingletonClass (Ω i)]
    [∀ i, Countable (X i)] [∀ i, MeasurableSingletonClass (X i)]
    [MeasurableSpace W] [MeasurableSpace Y] [Countable Y] [MeasurableSingletonClass Y]
    [Nonempty Y] {n s : ι → ℕ} (P Q : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]
    (d : ∀ i, Ω i → X i × (Fin (n i) → Y)) (K : Kernel W Y) [IsMarkovKernel K]
    (g : ∀ i, Fin (n i) → X i → W) (R : Measure (W × Y)) {C B : ℝ}
    (b : ∀ i, Ω i → ℕ) (hn : ∀ᶠ i in l, 0 < n i)
    (hs : Tendsto (fun i => (s i : ℝ) / (n i : ℝ)) l (𝓝 0))
    (hb : ∀ᶠ i in l, Integrable (fun a => (b i a : ℝ)) (P i) ∧
        (∫ a, (b i a : ℝ) ∂(P i)) ≤ B * s i)
    (h : ∀ᶠ i in l, ∀ a, (P i).real {a} ≤ Real.exp (C * s i) * 2 ^ b i a * (Q i).real {a})
    (hq : ∀ᶠ i in l, ∀ x y, ((Q i).map (d i)) {(x,y)} =
        ((Q i).map (d i)).fst {x} * ∏ j, K (g i j x) {y j})
    (hr : ∀ᶠ i in l, ∀ j, (P i).map (fun a => (g i j (d i a).1,(d i a).2 j)) = R) :
    localKL R K = 0 := by
  have hu : Tendsto (fun i => ((C + B * Real.log 2) * (s i : ℝ)) / (n i : ℝ)) l (𝓝 0) := by
    simpa only [mul_zero,mul_div_assoc] using hs.const_mul (C + B * Real.log 2)
  refine localKL_eq_zero_of_boundary hn ?_ hu
  filter_upwards [hb,h,hq,hr] with i hbi hi hqi hri
  refine (mul_localKL_le_boundary (P i) (Q i) (d i) K (g i) R hbi.1 hi hqi hri).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [add_mul,mul_right_comm B]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hbi.2 (Real.log_nonneg one_le_two))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current
end
