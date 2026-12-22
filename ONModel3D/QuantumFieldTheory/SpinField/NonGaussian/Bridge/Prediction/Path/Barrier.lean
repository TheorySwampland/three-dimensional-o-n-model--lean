module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Path.Primitive

/-! An exponential upper boundary for uncompleted paths. The
extra unit in its rate supplies the strict margin for mesh comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Path

open Filter MeasureTheory
open scoped Topology ENNReal
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {g : Bridge.Graph I E} {T F H : I → (I → ℝ) → ℝ} {q : I → ℝ}

def barrier (g : Bridge.Graph I E) (q : I → ℝ) :=
  Real.exp ((g.maxRate+1) * ∑ i, q i)

theorem barrier_cont (g : Bridge.Graph I E) : Continuous (barrier g) := by
  unfold barrier
  fun_prop

theorem barrier_pos (g : Bridge.Graph I E) (q : I → ℝ) : 0 < barrier g q := Real.exp_pos _

theorem barrier_one (g : Bridge.Graph I E) (h₀ : 0 ≤ q) : 1 ≤ barrier g q :=
  Real.one_le_exp (mul_nonneg (add_nonneg g.maxRate_nonneg zero_le_one)
    (Finset.sum_nonneg fun i _ => h₀ i))

theorem total_update (q : I → ℝ) (i : I) (x : ℝ) :
    ∑ j, Function.update q i x j = x + ∑ j ∈ Finset.univ.erase i, q j := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),Function.update_self]
  exact congrArg (x+·) (Finset.sum_congr rfl fun j hj => Function.update_of_ne
    (Finset.mem_erase.mp hj).1 ..)

theorem barrier_deriv (g : Bridge.Graph I E) (i : I) (q : I → ℝ) (x : ℝ) :
    HasDerivAt (fun t => barrier g (Function.update q i t))
      ((g.maxRate+1) * barrier g (Function.update q i x)) x := by
  simp only [barrier,total_update]
  have h := ((((hasDerivAt_id' x).add_const (∑ j ∈ Finset.univ.erase i, q j)).const_mul
    (g.maxRate+1))).exp
  rw [mul_one,mul_comm (Real.exp _)] at h
  exact h

theorem barrier_step (g : Bridge.Graph I E) (C : ℝ)
    (i : I) (q : I → ℝ) (x y : ℝ) :
    (∫ t in x..y, (g.maxRate+1) * (C * barrier g (Function.update q i t))) =
      C * barrier g (Function.update q i y) - C * barrier g (Function.update q i x) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t _
    rw [mul_left_comm]
    exact (barrier_deriv g i q t).const_mul C
  exact (continuous_const.mul (continuous_const.mul
    (along (barrier_cont g) i q))).intervalIntegrable ..

theorem barrier_rate (g : Bridge.Graph I E) {C : ℝ} (hc : 0 ≤ C)
    (i : I) (h₀ : 0 ≤ q) :
    C + (∑ j, g.jump i j * (C * barrier g q)) ≤ (g.maxRate+1) * (C * barrier g q) := by
  rw [← Finset.sum_mul,add_mul,one_mul,add_comm]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (g.sum_jump_le _) (mul_nonneg hc (barrier_pos g _).le))
    (le_mul_of_one_le_right hc (barrier_one _ h₀))

def cap (g : Bridge.Graph I E) (C : ℝ) (_ : I) (q : I → ℝ) := C * barrier g q

theorem cap_regular (g : Bridge.Graph I E) {C : ℝ} (hc : 0 ≤ C) : Regular (cap g C) :=
  ⟨fun _ => continuous_const.mul (barrier_cont _),
    fun _ _ _ _ => mul_nonneg hc (barrier_pos g _).le⟩

theorem cap_le (g : Bridge.Graph I E) {C : ℝ} (hc : 0 ≤ C)
    (ht : Regular T) (hb : ∀ i q, 0 ≤ q → q ≤ 1 → T i q ≤ C) :
    Le (next g T (cap g C)) (cap g C) := by
  intro i q h₀ h₁
  have he := barrier_step g C i q 0 (q i)
  rw [Function.update_eq_self] at he
  refine le_trans ?_ ((he.le).trans (sub_le_self _
    (mul_nonneg hc (barrier_pos g _).le)))
  apply intervalIntegral.integral_mono_on (show 0 ≤ q i from h₀ i)
    ((along ((ht.rate (cap_regular _ hc) g).1 i) i q).intervalIntegrable ..)
    ((continuous_const.mul (continuous_const.mul (along (barrier_cont g) i q))).intervalIntegrable ..)
  intro t hu
  obtain ⟨hs,hy⟩ := inside h₀ h₁ hu
  exact (add_le_add (hb i _ hs hy) le_rfl).trans (barrier_rate g hc i hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Path
end
