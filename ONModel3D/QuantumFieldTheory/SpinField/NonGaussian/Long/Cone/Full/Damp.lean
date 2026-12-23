module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks.Linear

/-! Average over loops rooted with weights v. One step removes a rooted loop or keeps the radii. On the integral of any path the n-th power multiplies the path by the n-th power of one minus its weighted absolute time. The same average applies to every path at once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full

open MeasureTheory
open Bridge Bridge.Chain Bridge.Chain.Marks
open scoped ENNReal
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Bridge.Graph I E)
  {q r : I → ℝ} {v : I → ℝ} {a b x : I} {f h : Reading I} {n : ℕ}

/-- One rooted loop is removed at a site chosen with weight v. -/
def loop (v : I → ℝ) (f : Reading I) : Reading I := fun q =>
  ∑ x, ENNReal.ofReal (v x) * (act (bare g x x) (fun r => Z g r * f r) q / Z g q +
    ENNReal.ofReal (1-q x) * f q)

/-- The normalised integral of a path with terminal weight F. -/
def path (k : Kernel I) (F : Reading I) : Reading I := fun q =>
  act k (fun r => Z g r * F r) q / Z g q

theorem measurable_path (k : Kernel I) {F : Reading I} (hF : Measurable F) :
    Measurable (path g k F) :=
  (measurable_act _ ((measurable_Z g).mul hF)).div (measurable_Z g)

theorem measurable_loop (v : I → ℝ) (hf : Measurable f) : Measurable (loop g v f) :=
  Finset.measurable_sum _ fun x _ => ((((measurable_act _ ((measurable_Z g).mul hf)).div
    (measurable_Z g)).add (((measurable_const.sub (measurable_pi_apply x)).ennreal_ofReal).mul hf)).const_mul _)

theorem loop_mono (v : I → ℝ) (hq : 0 ≤ q) (hh : ∀ r, 0 ≤ r → r ≤ q → f r ≤ h r) :
    loop g v f q ≤ loop g v h q :=
  Finset.sum_le_sum fun _ _ => mul_le_mul_right (add_le_add
    (ENNReal.div_le_div_right (below _ hq fun r h₀ h₁ => mul_le_mul_right (hh r h₀ h₁) _) _)
    (mul_le_mul_right (hh q hq le_rfl) _)) _

omit [DecidableEq I] in
theorem measurable_weighted (hf : Measurable f) : Measurable fun r => Z g r * f r :=
  (measurable_Z g).mul hf

theorem loop_add (v : I → ℝ) (hf : Measurable f) (h : Reading I) (q : I → ℝ) :
    loop g v (fun r => f r + h r) q = loop g v f q + loop g v h q := by
  simp only [loop,mul_add]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [act_add _ (measurable_weighted g hf),ENNReal.add_div]
  ring

/-- The iterated average over rooted loops. -/
def damp (v : I → ℝ) (n : ℕ) (f : Reading I) : Reading I := (loop g v)^[n] f

theorem damp_succ (v : I → ℝ) (n : ℕ) (f : Reading I) :
    damp g v (n+1) f = damp g v n (loop g v f) := Function.iterate_succ_apply ..

theorem measurable_damp (v : I → ℝ) (n : ℕ) (hf : Measurable f) : Measurable (damp g v n f) := by
  induction n generalizing f with
  | zero => exact hf
  | succ n ih => rw [damp_succ]; exact ih (measurable_loop g v hf)

theorem damp_mono (v : I → ℝ) (n : ℕ) (hq : 0 ≤ q) (hh : ∀ r, 0 ≤ r → r ≤ q → f r ≤ h r) :
    damp g v n f q ≤ damp g v n h q := by
  induction n generalizing f h with
  | zero => exact hh q hq le_rfl
  | succ n ih =>
    rw [damp_succ,damp_succ]
    exact ih fun r h₀ h₁ => loop_mono g v h₀ fun u hu hu' => hh u hu (hu'.trans h₁)

theorem damp_congr (v : I → ℝ) (n : ℕ) (hq : 0 ≤ q) (hh : ∀ r, 0 ≤ r → r ≤ q → f r = h r) :
    damp g v n f q = damp g v n h q :=
  le_antisymm (damp_mono g v n hq fun r h₀ h₁ => (hh r h₀ h₁).le)
    (damp_mono g v n hq fun r h₀ h₁ => (hh r h₀ h₁).ge)

theorem damp_add (v : I → ℝ) (n : ℕ) (hf : Measurable f) (hh : Measurable h) (q : I → ℝ) :
    damp g v n (fun r => f r + h r) q = damp g v n f q + damp g v n h q := by
  induction n generalizing f h with
  | zero => rfl
  | succ n ih =>
    rw [damp_succ,damp_succ,damp_succ,← ih (measurable_loop g v hf) (measurable_loop g v hh)]
    exact congrArg (fun F => damp g v n F q) (funext fun r => loop_add g v hf h r)

theorem loop_scale (v : I → ℝ) (hf : Measurable f) (c : ℝ≥0∞) (q : I → ℝ) :
    loop g v (fun r => c * f r) q = c * loop g v f q := by
  simp only [loop]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [show (fun r => Z g r * (c * f r)) = fun r => c * (Z g r * f r) from
    funext fun _ => mul_left_comm ..,act_scale _ (measurable_weighted g hf),mul_div_assoc]
  ring

theorem damp_scale (v : I → ℝ) (n : ℕ) (hf : Measurable f) (c : ℝ≥0∞) (q : I → ℝ) :
    damp g v n (fun r => c * f r) q = c * damp g v n f q := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [damp_succ,damp_succ,← ih (measurable_loop g v hf)]
    exact congrArg (fun F => damp g v n F q) (funext fun r => loop_scale g v hf c r)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full
end
