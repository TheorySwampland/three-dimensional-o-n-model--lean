module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.History.Recovery
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Mass

/-! Use the very same incoming masses as the height filter, including
the subdivision across gaps and the auxiliary waves. The graph, word
space and wave table can all change along the sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.History

open Budget Height MeasureTheory Filter
open scoped ENNReal Topology

variable {x : ℕ → ℝ} {η a γ C : ℝ} {k₀ k J d₀ : ℕ}

/-- Enlarging to an earlier filter only uses the word up to the earlier
arrival. In the comparison the endpoint and word may be different, provided
the earlier tests agree. -/
theorem weight_le_ancestor {I Ω : Type*} {L : List Segment} {N i j : ℕ}
    {E : Event I Ω} {b b' : I} {w w' : List I} {ω ω' : Ω}
    (hL : Admissible x η k₀ k J N L) (ha : 0 ≤ a)
    (hi : i ≤ L.length) (hj : j ≤ i)
    (he : ∀ t ∈ L.take j, ω ∈ E t b w ↔ ω' ∈ E t b' w') :
    weight a (L.take i) E b w ω ≤ weight a (L.take j) E b' w' ω' := by
  rw [← weight_congr (a := a) he]
  clear he
  induction hj with
  | refl => exact le_rfl
  | @step i h ih =>
    have hii : i < L.length := hi
    have hv := hL.valid L[i] (List.getElem_mem hii)
    have huv : L[i].u ≤ L[i].v := by
      unfold Segment.Valid at hv
      split at hv <;> omega
    exact (weight_bounds hii ha huv).2.trans (ih hii.le)

variable {ι : Type*} {F : Filter ι} {N i : ι → ℕ} {L : ι → List Segment}
  {I Ω : ι → Type*} [∀ n, MeasurableSpace (Ω n)]
  {μ : (n : ι) → Measure (Ω n)} {T : (n : ι) → Finset (I n)}
  {B : (n : ι) → I n → List (I n) → ℝ≥0∞} {E : (n : ι) → Event (I n) (Ω n)}
  {loss : ι → ℝ≥0∞}

/-- A fixed-multiplier estimate is only needed above a threshold V which
can depend on the multiplier. Both the index and outer exponent must tend
to infinity, with no condition on the ratio of two successive radii. -/
theorem recovery_mass (hL : ∀ n, Admissible x η k₀ k J (N n) (L n))
    (ha : 0 ≤ a) (h₀ : 0 < k₀) (hk : 0 < k)
    (hi : ∀ n, i n < (L n).length) (ht : Tendsto i F atTop)
    (hv : Tendsto (fun n => ((L n)[i n]'(hi n)).v) F atTop)
    (h : a < γ) (hC : 0 ≤ C)
    (hprobe : ∀ d ≥ d₀, ∃ V, ∀ n, V ≤ ((L n)[i n]'(hi n)).v → ∀ j,
      Room (L n) (i n) j d →
      loss n ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-γ * d)) *
        mass (μ n) (T n) (B n) a (L n) (E n) j) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in F, loss n ≤ ENNReal.ofReal ε *
      mass (μ n) (T n) (B n) a (L n) (E n) (i n) := by
  intro ε hε
  refine recovery (M := fun n => mass (μ n) (T n) (B n) a (L n) (E n))
    (d₀ := d₀) hL ?_ h₀ hk hi ht h hC ?_ hε
  · intro n t ht
    exact reserve_mul_mass_le ht ha
      (((hL n).valid (L n)[t] (List.getElem_mem ht)).lt h₀ hk).le
  · intro d hd
    obtain ⟨V, hV⟩ := hprobe d hd
    exact (hv.eventually (eventually_ge_atTop V)).mono hV

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.History
end
