module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Window.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A charge gap in a sharp box implies a plateau deficit at every
fixed larger dyadic scale. The comparison keeps the temperature
unchanged and is uniform over the whole closed band. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Series

open Critical NonGaussian NonGaussian.Mesh StatisticalMechanics.PhaseDiagram

/-- Each old quartet survives in the larger box. All other terms
are nonnegative by the free-state cumulant sign. -/
theorem deficit_mono (β : Band) : Monotone (boxDeficit (XY.freeState β)) := by
  intro r R h
  rw [boxDeficit_eq_sum, boxDeficit_eq_sum]
  let f : (Fin 4 → ↥(box r)) → (Fin 4 → ↥(box R)) :=
    fun x i => ⟨(x i).val, Cut.box_subset h (x i).property⟩
  have hf : Function.Injective f := by
    intro x y he
    funext i
    exact Subtype.ext (congrArg (fun z : ↥(box R) => z.val) (congrFun he i))
  exact Finset.sum_le_sum_of_injOn f hf.injOn (Finset.subset_univ _) (fun _ _ => le_rfl)
    (fun _ _ _ => neg_nonneg.mpr (free_latticeCumulant_nonpos (in_band β.property).1.le _))

private theorem normalization (β : Band) {r M : ℕ} (hr : 0 < r) (hM : 0 < M) :
    (↑(M*r : ℕ) : ℝ)^3 * boxSum (XY.freeState β) (M*r) ≤
      (2 * slidingConstant * (M : ℝ)^5) * boxVariance (XY.freeState β) r := by
  have hs := slidingConstant_pos
  have hp : 0 < boxSum (XY.freeState β) r := Length.positive (in_band β.property) r
  have hv : (r : ℝ)^3 * boxSum (XY.freeState β) r / 2 ≤ boxVariance (XY.freeState β) r :=
    le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) _) hp.le)
      (by norm_num)) ((input β).boxVariance_lower r)
  have hu := Ratio.Window.box_multiple (Return.Active.band β) hr hM
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (↑(M*r : ℕ) : ℝ)^3)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hv (by positivity))
  rw [Nat.cast_mul]
  ring

/-- The loss for a fixed displacement depends only on the displacement
and the uniform sliding constant. -/
theorem gap_shift (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ β : Band, ∀ i : ℕ, ε ≤ Charge.gap (XY.freeState β) (2^i) →
      δ ≤ -fourthCumulant (row β (i+d)) first (fun _ => plateau) := by
  let M := (2 : ℕ)^d
  let C := 2 * slidingConstant * (M : ℝ)^5
  have hM : 0 < M := by unfold M; positivity
  have hs := slidingConstant_pos
  have hc : 0 < C := by unfold C; positivity
  refine ⟨ε * 3 / C^2, by positivity, ?_⟩
  intro β i h
  let ν := XY.freeState (β : ℝ)
  let r := (2 : ℕ)^i
  have hr : 0 < r := by unfold r; positivity
  have hx : 0 < boxSum ν (M*r) := Length.positive (in_band β.property) _
  have hv : 0 < boxVariance ν r := by
    have hp : 0 < boxSum ν r := Length.positive (in_band β.property) _
    exact lt_of_lt_of_le (by positivity) ((input β).boxVariance_lower r)
  rw [gap_eq β hr, le_div_iff₀ (by norm_num), le_div_iff₀ (by positivity)] at h
  refine le_trans ?_ (deficit_le β (i+d))
  rw [show 2^(i+d) = M*r by unfold M r; rw [pow_add, mul_comm]]
  change ε * 3 / C^2 ≤ boxDeficit ν (M*r) / ((↑(M*r : ℕ) : ℝ)^3 * boxSum ν (M*r))^2
  rw [le_div_iff₀ (by positivity)]
  have hu : (↑(M*r : ℕ) : ℝ)^3 * boxSum ν (M*r) ≤ C * boxVariance ν r :=
    normalization β hr hM
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 2)
    (by positivity : 0 ≤ ε * 3 / C^2)).trans ?_
  rw [mul_pow C (boxVariance ν r), ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  exact h.trans (deficit_mono β (Nat.le_mul_of_pos_left r hM))

/-- The reflecting box is two dyadic steps larger than the box
where the lower charge gap is detected. -/
theorem gap_two (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ β : Band, ∀ i : ℕ, ε ≤ Charge.gap (XY.freeState β) (2^i) →
      δ ≤ -fourthCumulant (row β (i+2)) first (fun _ => plateau) :=
  gap_shift 2 ε hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Series
