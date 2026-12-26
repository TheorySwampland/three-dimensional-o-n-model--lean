module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood.Bessel

/-! A local comparison of two angular tables. A nonnegative strength
may be increased without changing the conserved Fourier sector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood

open Finset MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side corner)
open Five.Angular (Flow)
open scoped Classical

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ b C K R d : ℝ}

/-- Local comparison data. Only the increment rates on the selected side
must be positive. In particular the common terminal strength may vanish. -/
structure Close (Δ d : ℝ) (i : Side E) (k k' : Side E → ℝ)
    (c c' : Side E × Fin m → ℝ) : Prop where
  step : 0 < Δ
  length : (m:ℝ)*Δ ≤ 1
  distance : 0 ≤ d
  hk : 0 ≤ k
  hk' : 0 ≤ k'
  hc : 0 ≤ c
  hc' : 0 ≤ c'
  first : k i ≤ k' i * Real.exp (2*d)
  second : k' i ≤ k i * Real.exp (2*d)
  same : ∀ l, l ≠ i → k l = k' l
  sameRate : ∀ l, l ≠ i → ∀ j, c (l,j) = c' (l,j)
  lower : ∀ j, 1/(4*Δ) ≤ c (i,j)
  lower' : ∀ j, 1/(4*Δ) ≤ c' (i,j)
  near : ∀ j, |c (i,j) - c' (i,j)| ≤ 4*d/Δ

variable {i : Side E} {k k' : Side E → ℝ} {c c' : Side E × Fin m → ℝ}

theorem Close.symm (h : Close Δ d i k k' c c') : Close Δ d i k' k c' c where
  step := h.step
  length := h.length
  distance := h.distance
  hk := h.hk'
  hk' := h.hk
  hc := h.hc'
  hc' := h.hc
  first := h.second
  second := h.first
  same := fun l hl => (h.same l hl).symm
  sameRate := fun l hl j => (h.sameRate l hl j).symm
  lower := h.lower'
  lower' := h.lower
  near := fun j => (abs_sub_comm _ _).trans_le (h.near j)

variable [Fintype E]

theorem base_mono (u v : E → V) (hk : 0 ≤ k) (hle : k ≤ k') (t : E → ℝ)
    (n : Flow (Side E)) : Chain.base u v k t n ≤ Chain.base u v k' t n := by
  unfold Chain.base Five.Angular.atom XY.Current.sector
  split
  · refine prod_le_prod₀ ?_ ?_
    · exact fun a _ => div_nonneg (pow_nonneg (mul_nonneg (div_nonneg (hk a.1) zero_le_two)
        (Real.exp_pos _).le) _) (by positivity)
    · intro a _
      refine div_le_div_of_nonneg_right (pow_le_pow_left₀ ?_ ?_ _) (by positivity)
      · exact mul_nonneg (div_nonneg (hk a.1) zero_le_two) (Real.exp_pos _).le
      · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hle a.1) zero_le_two)
          (Real.exp_pos _).le
  · exact le_rfl

theorem Close.base_le (h : Close Δ d i k k' c c') (u v : E → V) (t : E → ℝ)
    (n : Flow (Side E)) :
    Chain.base u v k t n ≤ Chain.base u v k' t n * Real.exp (2*d*Arrow.total n i) := by
  have he : k ≤ Arrow.scale k' (Pi.single i 1) (2*d) := by
    intro l
    by_cases hl : l = i
    · simpa [hl, Arrow.scale] using h.first
    · simp [Arrow.scale, Pi.single_eq_of_ne hl, h.same l hl]
  refine (base_mono u v h.hk he t n).trans_eq ?_
  rw [Chain.base, Arrow.atom_scale, Arrow.load_single]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood
end
