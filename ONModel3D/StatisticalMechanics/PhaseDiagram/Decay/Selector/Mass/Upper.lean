module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mass.Line
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The mass of the Newton kernel in a thin tube is at most twice the logarithm of its shape,
non-gaussianity/plateau/tube.md, (4), and the part near a point is bounded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mass

open MeasureTheory Set
open scoped ENNReal

/-- The space of positions. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The box with the lower corner `c` and the sides `w`. -/
def slab (c w : Fin 3 → ℝ) : Set Space := {u | ∀ k, u k ∈ Icc (c k) (c k + w k)}

/-- The sides of a tube. -/
def sides (δ l : ℝ) : Fin 3 → ℝ := ![δ, δ, l]

theorem measurableSet_slab (c w : Fin 3 → ℝ) : MeasurableSet (slab c w) := by
  have : slab c w = ⋂ k, (fun u : Space => u k) ⁻¹' Icc (c k) (c k + w k) := by
    ext u; simp [slab]
  rw [this]
  exact MeasurableSet.iInter fun k => measurableSet_Icc.preimage (by fun_prop)

/-- A product of functions of single coordinates. -/
theorem lintegral_product {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    (f : Fin n → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ t, f i t ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := (measurePreserving_piFinSuccAbove μ 0).symm.lintegral_comp_emb
      (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm.measurableEmbedding
      (fun x => ∏ i, f i (x i))
    rw [← h1, Fin.prod_univ_succ, ← ih (fun i => μ i.succ) (fun i => f i.succ) fun i => hf i.succ,
      ← lintegral_prod_mul (hf 0).aemeasurable (Finset.measurable_fun_prod _ fun i _ =>
        (hf i.succ).comp (measurable_pi_apply i)).aemeasurable]
    refine lintegral_congr fun z => ?_
    rw [Fin.prod_univ_succ]
    rfl

/-- A product over a box. -/
theorem lintegral_slab (c w : Fin 3 → ℝ) (f : Fin 3 → ℝ → ℝ≥0∞) (hf : ∀ k, Measurable (f k)) :
    ∫⁻ u in slab c w, ∏ k, f k (u k) = ∏ k, ∫⁻ t in Icc (c k) (c k + w k), f k t := by
  have h1 := (PiLp.volume_preserving_ofLp (Fin 3)).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding (fun u => ∏ k, f k (u k))
    (univ.pi fun k => Icc (c k) (c k + w k))
  have h2 : (WithLp.ofLp ⁻¹' (univ.pi fun k => Icc (c k) (c k + w k)) : Set Space) = slab c w := by
    ext u; simp [slab, Pi.le_def, forall_and]
  rw [h2] at h1
  refine h1.trans ?_
  rw [volume_pi, Measure.restrict_pi_pi, lintegral_product _ _ hf]

theorem coord_le (x : Space) (k : Fin 3) : |x k| ≤ ‖x‖ := by
  simpa using PiLp.norm_apply_le x k

theorem root_anti {a b : ℝ} (hab : a ≤ b) :
    ENNReal.ofReal b ^ (-(1 / 2) : ℝ) ≤ ENNReal.ofReal a ^ (-(1 / 2) : ℝ) := by
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hab) (by norm_num))

/-- The kernel is at most the inverse length along the tube, or a product of roots. -/
theorem kernel_le {δ : ℝ} (hδ : 0 < δ) (X u : Space) : ENNReal.ofReal (‖X - u‖⁻¹) ≤
    (if δ ≤ |u 2 - X 2| then ENNReal.ofReal (|u 2 - X 2|⁻¹) else 0) +
      ENNReal.ofReal |u 0 - X 0| ^ (-(1 / 2) : ℝ) * ENNReal.ofReal |u 1 - X 1| ^ (-(1 / 2) : ℝ) *
        if |u 2 - X 2| ≤ δ then 1 else 0 := by
  have hc (k : Fin 3) : |u k - X k| ≤ ‖X - u‖ := by
    have := coord_le (X - u) k
    rwa [PiLp.sub_apply, abs_sub_comm] at this
  rcases (norm_nonneg (X - u)).eq_or_lt with h0 | h0
  · rw [← h0, inv_zero, ENNReal.ofReal_zero]
    exact zero_le
  by_cases h : δ ≤ |u 2 - X 2|
  · rw [ite_eq_left h]
    exact le_add_right (ENNReal.ofReal_le_ofReal (inv_anti₀ (hδ.trans_le h) (hc 2)))
  · refine le_trans ?_ le_add_self
    rw [ite_eq_left (not_le.mp h).le, mul_one]
    refine le_trans (le_of_eq ?_) (mul_le_mul' (root_anti (hc 0)) (root_anti (hc 1)))
    have h1 : ENNReal.ofReal ‖X - u‖ ≠ 0 := by simpa using norm_pos_iff.mp h0
    rw [← ENNReal.rpow_add _ _ h1 ENNReal.ofReal_ne_top, ENNReal.ofReal_inv_of_pos h0,
      ← ENNReal.rpow_neg_one]
    norm_num

/-- The kernel over a tube from any point. -/
theorem mass_le {δ l : ℝ} (hδ : 0 < δ) (hl : 0 ≤ l) (c : Fin 3 → ℝ) (X : Space) :
    ∫⁻ u in slab c (sides δ l), ENNReal.ofReal (‖X - u‖⁻¹) ≤
      ENNReal.ofReal (δ ^ 2 * (2 * Real.log (1 + l / δ) + 50)) := by
  let f : Fin 3 → ℝ → ℝ≥0∞ := ![fun _ => 1, fun _ => 1,
    fun t => if δ ≤ |t - X 2| then ENNReal.ofReal (|t - X 2|⁻¹) else 0]
  let g : Fin 3 → ℝ → ℝ≥0∞ := ![fun t => ENNReal.ofReal |t - X 0| ^ (-(1 / 2) : ℝ),
    fun t => ENNReal.ofReal |t - X 1| ^ (-(1 / 2) : ℝ), fun t => if |t - X 2| ≤ δ then 1 else 0]
  have hf (k : Fin 3) : Measurable (f k) := by
    fin_cases k
    · exact measurable_const
    · exact measurable_const
    · exact Measurable.ite (measurableSet_le measurable_const (by fun_prop)) (by fun_prop) measurable_const
  have hg (k : Fin 3) : Measurable (g k) := by
    fin_cases k
    · change Measurable fun t => ENNReal.ofReal |t - X 0| ^ (-(1 / 2) : ℝ); fun_prop
    · change Measurable fun t => ENNReal.ofReal |t - X 1| ^ (-(1 / 2) : ℝ); fun_prop
    · exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const measurable_const
  have hs := Real.sqrt_pos.mpr hδ
  have hlog : 0 ≤ Real.log (1 + l / δ) :=
    Real.log_nonneg (by have h : 0 ≤ l / δ := by positivity
                        linarith)
  have hmf : Measurable fun u : Space => ∏ k, f k (u k) :=
    Finset.measurable_fun_prod _ fun k _ => (hf k).comp (by fun_prop)
  calc _ ≤ ∫⁻ u in slab c (sides δ l), (∏ k, f k (u k) + ∏ k, g k (u k)) := by
        refine lintegral_mono fun u => (kernel_le hδ X u).trans (le_of_eq ?_)
        rw [Fin.prod_univ_three, Fin.prod_univ_three]
        simp [f, g]
    _ = ∏ k, (∫⁻ t in Icc (c k) (c k + sides δ l k), f k t) +
        ∏ k, ∫⁻ t in Icc (c k) (c k + sides δ l k), g k t := by
        rw [lintegral_add_left hmf, lintegral_slab _ _ _ hf, lintegral_slab _ _ _ hg]
    _ ≤ ENNReal.ofReal (δ ^ 2 * (2 * Real.log (1 + l / δ))) + ENNReal.ofReal (δ ^ 2 * 50) := by
        refine add_le_add ?_ ?_
        · rw [Fin.prod_univ_three]
          have h1 (c : ℝ) : ∫⁻ _t in Icc c (c + δ), (1 : ℝ≥0∞) = ENNReal.ofReal δ := by simp
          have h2 := long_le (X := X 2) (c := c 2) hδ hl
          have h3 : (∫⁻ t in Icc (c 0) (c 0 + sides δ l 0), f 0 t) = ENNReal.ofReal δ := h1 (c 0)
          have h4 : (∫⁻ t in Icc (c 1) (c 1 + sides δ l 1), f 1 t) = ENNReal.ofReal δ := h1 (c 1)
          rw [h3, h4, sq, ENNReal.ofReal_mul (show 0 ≤ δ * δ by positivity), ENNReal.ofReal_mul hδ.le]
          exact mul_le_mul_right h2 _
        · rw [Fin.prod_univ_three]
          have h2 : ∫⁻ t in Icc (c 2) (c 2 + l), (if |t - X 2| ≤ δ then (1 : ℝ≥0∞) else 0) ≤
              ENNReal.ofReal (2 * δ) := by
            have h3 : (fun t => if |t - X 2| ≤ δ then (1 : ℝ≥0∞) else 0) =
                (Icc (X 2 - δ) (X 2 + δ)).indicator fun _ => 1 := by
              funext t
              by_cases h : |t - X 2| ≤ δ
              · rw [ite_eq_left h, indicator_of_mem]
                have := abs_le.mp h
                exact ⟨by linarith, by linarith⟩
              · rw [ite_eq_right h, indicator_of_notMem]
                exact fun h' => h (abs_le.mpr ⟨by linarith [h'.1], by linarith [h'.2]⟩)
            refine (setLIntegral_le_lintegral _ _).trans ?_
            rw [h3, lintegral_indicator measurableSet_Icc]
            simp only [lintegral_const, one_mul, Measure.restrict_apply, MeasurableSet.univ, univ_inter,
              Real.volume_Icc]
            exact ENNReal.ofReal_le_ofReal (by linarith)
          have h4 := mul_le_mul' (mul_le_mul' (root_le (X := X 0) (c := c 0) hδ)
            (root_le (X := X 1) (c := c 1) hδ)) h2
          refine h4.trans (le_of_eq ?_)
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have := Real.mul_self_sqrt hδ.le
          linear_combination 50 * δ * this
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mass
end
