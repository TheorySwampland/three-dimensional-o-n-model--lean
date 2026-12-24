module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Mark

/-! One marked loop in the gas of all three colours. A mark on the third colour is a mark
on a loop which avoids the site of the field -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator


open scoped ENNReal
open MeasureTheory PhaseDiagram LeeYang FixedCenter.Large FixedCenter.Large.Plane

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+} {a b c : Fin N}
  {u v : E → I} {J₀ J : E → ℝ} {h : I → ℝ} {κ κ₁ κ₂ : Ring I E → ℝ≥0∞}

/-- The loops of all colours without rotation. -/
def whole (u v : E → I) (J : E → ℝ) (h : I → ℝ) : Ring I E → ℝ≥0∞ :=
  ringWeight u v (Sum.elim J h) 0 + free u v (plain u v J h)

/-- The gas of all colours with one loop of weight `κ`. -/
def insertion (a b c : Fin N) (u v : E → I) (J₀ J : E → ℝ) (h : I → ℝ) (κ : Ring I E → ℝ≥0∞) :
    ℝ≥0∞ :=
  gas u v (whole u v J h) (step (ringVisits u v) κ (moments a b c u v J₀))

theorem colour_whole (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ i, 0 ≤ h i) (ρ : Ring I E → ℝ≥0∞) : colour a b c u v J₀ J h 0 ρ =
      gas u v (ringWeight u v (Sum.elim J h) 0 + free u v ρ) (moments a b c u v J₀) := by
  have h0 : (Sum.elim (0 : E → ℝ) 0 : E ⊕ I → ℝ) = 0 := by
    funext k
    cases k <;> rfl
  rw [colour_gas hab hac hbc hJ hh, h0]

theorem insertion_mono (hκ : κ₁ ≤ κ₂) :
    insertion a b c u v J₀ J h κ₁ ≤ insertion a b c u v J₀ J h κ₂ :=
  soup_mono le_rfl (step_mono hκ le_rfl) 0

theorem insertion_add (κ₁ κ₂ : Ring I E → ℝ≥0∞) : insertion a b c u v J₀ J h (κ₁ + κ₂) =
    insertion a b c u v J₀ J h κ₁ + insertion a b c u v J₀ J h κ₂ := by
  rw [insertion, step_weight_add, gas, soup_add]
  rfl

theorem insertion_const_mul (r : ℝ≥0∞) (κ : Ring I E → ℝ≥0∞) :
    insertion a b c u v J₀ J h (fun l => r * κ l) = r * insertion a b c u v J₀ J h κ := by
  have h1 : step (ringVisits u v) (fun l => r * κ l) (moments a b c u v J₀) =
      fun m => r * step (ringVisits u v) κ (moments a b c u v J₀) m := by
    funext m
    simp only [step, ← ENNReal.tsum_mul_left, mul_assoc]
  rw [insertion, h1, gas_const_mul]
  rfl

theorem insertion_sum {ι : Type*} (S : Finset ι) (κ : ι → Ring I E → ℝ≥0∞) :
    insertion a b c u v J₀ J h (fun l => ∑ i ∈ S, κ i l) =
      ∑ i ∈ S, insertion a b c u v J₀ J h (κ i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h0 := insertion_const_mul (a := a) (b := b) (c := c) (u := u) (v := v) (J₀ := J₀) (J := J)
      (h := h) 0 fun _ => 0
    simpa using h0
  | insert i S hi ih =>
    have he : (fun l => ∑ j ∈ insert i S, κ j l) = κ i + fun l => ∑ j ∈ S, κ j l := by
      funext l
      simp [Finset.sum_insert hi]
    rw [he, insertion_add, ih, Finset.sum_insert hi]

/-- The first order is a lower bound for the change of the weights. -/
theorem insertion_le {ρ : Ring I E → ℝ≥0∞} (hρ : whole u v J h + κ ≤ ρ) :
    gas u v (whole u v J h) (moments a b c u v J₀) + insertion a b c u v J₀ J h κ ≤
      gas u v ρ (moments a b c u v J₀) :=
  (soup_first _ _ _ _).trans (soup_mono hρ le_rfl 0)

/-- A mark on the third colour is a mark on a free loop. -/
theorem mark_eq (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ i, 0 ≤ h i) (κ : Ring I E → ℝ≥0∞) :
    mark a b c u v J h κ = insertion a b c u v J J h (free u v κ) := by
  have hR : Measurable fun σ : I → Spin N => ENNReal.ofReal (Real.exp (rest a b c u v J σ)) :=
    (continuous_rest.rexp).measurable.ennreal_ofReal
  have h0 : (Sum.elim (0 : E → ℝ) 0 : E ⊕ I → ℝ) = 0 := by
    funext k
    cases k <;> rfl
  have hX (q : Option I → ℕ) : Measurable fun σ : I → Spin N =>
      step (ringVisits u v) κ (axial (component c σ)) q :=
    measurable_iterate (measurable_axial (c := c)) 1 q
  simp only [mark, planePart_gas hJ hh, h0]
  rw [lintegral_two hR hX (measurable_radial 1), insertion, gas, gas, whole, soup_superpose]
  refine congrArg (fun G => soup (ringVisits u v) _ G 0) (funext fun m => ?_)
  let G (q : Option I → ℕ) : ℝ≥0∞ := if q none = 0 then
    step (ringVisits u v) (free u v κ) (moments a b c u v J) (m + q) else 0
  have hin (q : Option I → ℕ) : ∫⁻ σ, ENNReal.ofReal (Real.exp (rest a b c u v J σ)) *
      (step (ringVisits u v) κ (axial (component c σ)) q * radial (disc a b 1 σ) m) ∂prior I N = G q := by
    have hm (l : Ring I E) : Measurable fun σ : I → Spin N =>
        ENNReal.ofReal (Real.exp (rest a b c u v J σ)) *
          (axial (component c σ) (q + ringVisits u v l) * radial (disc a b 1 σ) m) :=
      hR.mul ((measurable_axial _).mul (measurable_radial 1 m))
    have e1 (σ : I → Spin N) : ENNReal.ofReal (Real.exp (rest a b c u v J σ)) *
        (step (ringVisits u v) κ (axial (component c σ)) q * radial (disc a b 1 σ) m) =
          ∑' l, κ l * (ENNReal.ofReal (Real.exp (rest a b c u v J σ)) *
            (axial (component c σ) (q + ringVisits u v l) * radial (disc a b 1 σ) m)) := by
      rw [step, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun l => by ring
    simp only [e1]
    rw [lintegral_tsum fun l => ((hm l).const_mul _).aemeasurable]
    simp only [lintegral_const_mul _ (hm _), G, step]
    by_cases hq : q none = 0
    · rw [ite_eq_left hq]
      refine tsum_congr fun l => ?_
      by_cases hl : ringVisits u v l none = 0
      · rw [lintegral_three hab hac hbc _ m (by simp [hq, hl]), free, ite_eq_left hl, add_assoc]
      · have hz (σ : I → Spin N) : axial (component c σ) (q + ringVisits u v l) = 0 :=
          axial_none σ (by simp [hl])
        simp [hz, free, hl]
    · rw [ite_eq_right hq]
      refine tsum_eq_zero_iff.mpr fun l => ?_
      have hz (σ : I → Spin N) : axial (component c σ) (q + ringVisits u v l) = 0 :=
        axial_none σ (by simp [hq])
      simp [hz]
  have hG : soup (ringVisits u v) (plain u v J h) G = soup (ringVisits u v) (free u v (plain u v J h)) G := by
    refine soup_congr_support (Q := fun q => q none ≠ 0) (fun q hq => ite_eq_right hq)
      (fun q l hq => by simp [hq]) fun l => ?_
    by_cases hl : ringVisits u v l none = 0
    · exact .inl (by simp [free, hl])
    · exact .inr fun q => by simp [hl]
  unfold gas
  rw [funext hin, hG]
  refine soup_congr_reach (P := fun q => q none = 0) rfl (fun q l hl hq => ?_) fun q hq =>
    ite_eq_left hq
  have h1 : ringVisits u v l none = 0 := by
    by_contra hc
    exact hl (by simp [free, hc])
  simp [hq, h1]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator
end
