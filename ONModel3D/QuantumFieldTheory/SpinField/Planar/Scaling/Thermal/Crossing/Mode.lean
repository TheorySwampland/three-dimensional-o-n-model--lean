module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Spectrum

/-! The two independent real coordinates of a radial mode. The partial
derivatives are bounded uniformly in spin on the region `l ≤ E`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing

open Filter Finset
open scoped Topology

/-- The Legendre weights are a probability distribution supported
in the interval from `-l` to `l`. -/
theorem abs_angular_le (l : ℕ) (f : ℝ → ℝ) {C : ℝ}
    (h : ∀ m : ℝ, -(l : ℝ) ≤ m → m ≤ l → |f m| ≤ C) : |angular l f| ≤ C := by
  have hone : angular l (fun _ => 1) = 1 := by
    simpa only [pow_zero, moment] using angular_pow l 0 (by omega)
  have hc : angular l (fun _ => C) = C := by
    simpa only [mul_one, hone] using angular_mul l C (fun _ => 1)
  refine le_trans ?_ hc.le
  unfold angular
  rw [abs_mul, abs_of_pos (by positivity : 0 < (4 ^ l : ℝ)⁻¹)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  have hi' : (i : ℝ) ≤ l := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
  have hi0 : (0 : ℝ) ≤ i := by positivity
  have hp : (0 : ℝ) ≤ (i.centralBinom : ℝ) * ((l - i).centralBinom : ℝ) := by positivity
  rw [abs_mul, abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left (h _ (by linarith) (by linarith)) hp

/-- A partial derivative in one of the two coordinates. -/
inductive Axis where
  | first
  | second

def Axis.step : Axis → ℝ → ℝ × ℝ
  | .first => fun t => (t, 0)
  | .second => fun t => (0, t)

def Axis.raise : Axis → ℕ × ℕ → ℕ × ℕ
  | .first => fun d => (d.1 + 1, d.2)
  | .second => fun d => (d.1, d.2 + 1)

@[simp] theorem Axis.step_zero (i : Axis) : i.step 0 = 0 := by cases i <;> rfl

theorem Axis.step_neg (i : Axis) (t : ℝ) : i.step (-t) = -i.step t := by
  cases i <;> simp [step]

theorem Axis.continuous (i : Axis) : Continuous i.step := by
  cases i <;> unfold step <;> fun_prop

/-- The partial of order `d` on one energy and spin block at the point
`z` of the split radial chart. -/
def mixed (Δ : ℝ) (d : ℕ × ℕ) (z : ℝ × ℝ) (x : ℝ × ℕ) : ℝ :=
  angular x.2 fun m => iteratedDeriv d.1 (leg Δ (x.1 + m)) z.1 *
    iteratedDeriv d.2 (leg Δ (x.1 - m)) z.2

theorem mixed_measurable (Δ : ℝ) (d : ℕ × ℕ) (z : ℝ × ℝ) :
    Measurable (mixed Δ d z) := by
  refine measurable_from_prod_countable_left fun l => Continuous.measurable ?_
  simp only [mixed, angular]
  apply continuous_const.fun_mul
  apply continuous_finsetSum
  intro i _
  apply continuous_const.fun_mul
  exact ((leg_continuous_energy Δ z.1 d.1).comp (continuous_id.fun_add continuous_const)).fun_mul
    ((leg_continuous_energy Δ z.2 d.2).comp (continuous_id.fun_sub continuous_const))

private theorem leg_translate (Δ X t : ℝ) (n : ℕ) (s : ℝ) :
    HasDerivAt (fun u => iteratedDeriv n (leg Δ X) (t + u))
      (iteratedDeriv (n + 1) (leg Δ X) (t + s)) s := by
  have hd := ((leg_smooth Δ X (n + 1)).differentiable_iteratedDeriv' n (t + s)).hasDerivAt
  rw [iteratedDeriv_succ]
  simpa only [Function.comp_def, mul_one] using hd.comp s ((hasDerivAt_id' s).const_add t)

theorem mixed_deriv (Δ : ℝ) (d : ℕ × ℕ) (i : Axis) (z : ℝ × ℝ) (x : ℝ × ℕ) (t : ℝ) :
    HasDerivAt (fun u => mixed Δ d (z + i.step u) x)
      (mixed Δ (i.raise d) (z + i.step t) x) t := by
  unfold mixed angular
  refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun j _ => HasDerivAt.const_mul _ ?_)
  cases i <;> simp only [Axis.step, Axis.raise, Prod.fst_add, Prod.snd_add, add_zero]
  · exact (leg_translate _ _ _ _ _).mul_const _
  · exact (leg_translate _ _ _ _ _).const_mul _

theorem mixed_bound (Δ : ℝ) (d : ℕ × ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), ∀ x : ℝ × ℕ,
      (x.2 : ℝ) ≤ x.1 → ‖mixed Δ d z x‖ ≤ C * Real.exp (ε * x.1) := by
  obtain ⟨A, hA, ha⟩ := Growth.leg_order Δ d.1 (ε / 2) (half_pos hε)
  obtain ⟨B, hB, hb⟩ := Growth.leg_order Δ d.2 (ε / 2) (half_pos hε)
  refine ⟨A * B, mul_pos hA hB, ?_⟩
  filter_upwards [continuous_fst.continuousAt.eventually ha,
    continuous_snd.continuousAt.eventually hb] with z ht hu
  intro x hx
  rw [Real.norm_eq_abs]
  refine abs_angular_le x.2 _ fun m hm hn => ?_
  rw [abs_mul]
  refine (mul_le_mul (ht (x.1 + m) (by linarith)) (hu (x.1 - m) (by linarith))
    (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm, ← Real.exp_add]
  congr 2
  ring

theorem mode_eq_mixed (Δ : ℝ) (a b : ℕ) (hn : a + b ≤ 11) (x : ℝ × ℕ) :
    Spectrum.mode Δ a b x = 2 ^ (11 - (a + b)) * mixed Δ (a, b) 0 x := by
  have ha : a ≤ 11 := by omega
  have hb : b ≤ 11 := by omega
  simp only [Spectrum.mode, block, mixed, Prod.fst_zero, Prod.snd_zero, leg_at_zero _ _ ha,
    leg_at_zero _ _ hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing
