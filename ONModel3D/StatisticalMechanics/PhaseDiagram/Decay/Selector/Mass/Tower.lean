module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mass.Lower
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mass.Order

/-! The normalized Newton kernels in nested thin tubes around one point satisfy the estimates
of `Nested`, with an error of the order of the inverse logarithm of the shapes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mass

open MeasureTheory Set
open scoped ENNReal

variable {ι : Type*} [LinearOrder ι]

/-- Nested tubes of width `δ i` and length `l i` around `x`, which stays away from their ends. -/
structure Tower (c : ι → Fin 3 → ℝ) (δ l : ι → ℝ) (x : Space) (θ : ℝ) : Prop where
  width : ∀ i, 0 < δ i
  shape : ∀ i, 2 * δ i ≤ l i
  margin : 0 < θ ∧ θ ≤ 1
  center : ∀ i, x ∈ slab (c i) (sides (δ i) (l i))
  low : ∀ i, c i 2 + θ * l i ≤ x 2
  high : ∀ i, x 2 + θ * l i ≤ c i 2 + l i
  nested : ∀ i j, i ≤ j → slab (c j) (sides (δ j) (l j)) ⊆ slab (c i) (sides (δ i) (l i))
  short : ∀ i j, i < j → 6 * l j ≤ δ i ∧ 2 * l j ≤ θ * l i

variable {c : ι → Fin 3 → ℝ} {δ l : ι → ℝ} {x : Space} {θ : ℝ} {n : ℕ}

/-- The tube of the index `i`. -/
def tube (c : ι → Fin 3 → ℝ) (δ l : ι → ℝ) (i : ι) : Set Space := slab (c i) (sides (δ i) (l i))

/-- The normalization by twice the logarithm of the shape. -/
def norm (δ l : ι → ℝ) (i : ι) : ℝ := (2 * Real.log (l i / δ i) * δ i ^ 2)⁻¹

/-- The normalized kernel. -/
def kernel (c : ι → Fin 3 → ℝ) (δ l : ι → ℝ) (i : ι) (x u : Space) : ℝ≥0∞ :=
  (tube c δ l i).indicator (fun u => ENNReal.ofReal (norm δ l i) * ENNReal.ofReal (‖x - u‖⁻¹)) u

/-- The margin with `k` of `n` steps left. -/
def room (θ : ℝ) (n k : ℕ) : ℝ := θ * (k + 1) / (2 * (n + 1))

/-- The part of a tube away from its ends. -/
def core (c : ι → Fin 3 → ℝ) (δ l : ι → ℝ) (θ : ℝ) (n k : ℕ) (i : ι) : Set Space :=
  tube c δ l i ∩ {u | c i 2 + room θ n k * l i ≤ u 2 ∧ u 2 + room θ n k * l i ≤ c i 2 + l i}

/-- The error. -/
def fault (θ : ℝ) (n : ℕ) (a : ℝ) : ℝ := (105 + (n + 1) + Real.log (2 * (n + 1) / θ)) / a

theorem Tower.log_pos (h : Tower c δ l x θ) (i : ι) : 0 < Real.log (l i / δ i) :=
  Real.log_pos ((one_lt_div (h.width i)).mpr (by linarith [h.shape i, h.width i]))

omit [LinearOrder ι] in
theorem lintegral_kernel (i : ι) (x : Space) (s : Set Space) :
    ∫⁻ u in s, kernel c δ l i x u = ENNReal.ofReal (norm δ l i) *
      ∫⁻ u in tube c δ l i ∩ s, ENNReal.ofReal (‖x - u‖⁻¹) := by
  have ht : MeasurableSet (tube c δ l i) := measurableSet_slab _ _
  simp only [kernel]
  rw [lintegral_indicator ht, Measure.restrict_restrict ht, lintegral_const_mul _ (by fun_prop)]

/-- A bound of the kernel on a set by its volume. -/
theorem lintegral_far {s : Set Space} {r : ℝ} (hs : MeasurableSet s) (hr : 0 < r) (x : Space)
    (h : ∀ u ∈ s, r ≤ ‖x - u‖) :
    ∫⁻ u in s, ENNReal.ofReal (‖x - u‖⁻¹) ≤ ENNReal.ofReal r⁻¹ * volume s := by
  refine (setLIntegral_mono' hs fun u hu => ENNReal.ofReal_le_ofReal
    (inv_anti₀ hr (h u hu))).trans ?_
  rw [setLIntegral_const]

theorem volume_slab (c w : Fin 3 → ℝ) (hw : ∀ k, 0 ≤ w k) :
    volume (slab c w) = ENNReal.ofReal (w 0 * w 1 * w 2) := by
  have h := lintegral_slab c w (fun _ _ => 1) fun _ => measurable_const
  simp only [Finset.prod_const_one, setLIntegral_one, Real.volume_Icc, add_sub_cancel_left,
    Fin.prod_univ_three] at h
  rw [h, ENNReal.ofReal_mul (mul_nonneg (hw 0) (hw 1)), ENNReal.ofReal_mul (hw 0)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mass
end
