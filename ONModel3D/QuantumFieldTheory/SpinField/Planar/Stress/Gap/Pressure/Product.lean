module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Wave

/-!
# Extending a Fourier comparison to the focusing kernel

Multiplication by a single factor gives three relative characters
with nonnegative coefficients. Finite induction handles every power
of the kernel.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure

open StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge

variable {V : Type}

def factor (i : V) : JointTest V :=
  (2 : ℝ) • (1 : JointTest V) + wave (XY.evaluation i)

private theorem factor_apply (i : V) (z a : Angles V) :
    factor i (z,a) = 2 + XY.re (z i / a i) := by
  change 2 * (1 : ℝ) + XY.re (z i / a i) = _
  rw [mul_one]

def focus (S : Finset V) (n : ℕ) : JointTest V :=
  ∏ i ∈ S ×ˢ Finset.range n, factor i.1

theorem focus_apply (S : Finset V) (n : ℕ) (z a : Angles V) :
    focus S n (z,a) = Twist.kernel S a n z := by
  simp only [focus, ContinuousMap.prod_apply, ContinuousMap.pow_apply, Finset.prod_product, factor_apply,
    Finset.prod_const, Finset.card_range, Twist.kernel]

private theorem factor_step (M : JointTest V →ₗ[ℝ] ℝ) (K : JointTest V)
    (i : V) (q : XY.Charge V) :
    M ((factor i * K) * wave q) =
      2 * M (K * wave q) + (1/2 : ℝ) *
        (M (K * wave (XY.evaluation i * q)) + M (K * wave (XY.evaluation i / q))) := by
  rw [mul_comm (factor i) K, mul_assoc, factor, add_mul, smul_mul_assoc, one_mul, wave_mul]
  simp only [mul_add, mul_smul_comm, map_add, map_smul, smul_eq_mul]

def LocalCharge (S : Finset V) (q : XY.Charge V) : Prop :=
  ∀ z w, (∀ i ∈ S, z i = w i) → q z = q w

private theorem compare_product {M N : JointTest V →ₗ[ℝ] ℝ} {S : Finset V}
    (h : ∀ q, LocalCharge S q → |M (wave q)| ≤ N (wave q)) (T : Finset (V × ℕ))
    (ht : ∀ i ∈ T, i.1 ∈ S) (q : XY.Charge V) (hq : LocalCharge S q) :
    |M ((∏ i ∈ T, factor i.1) * wave q)| ≤ N ((∏ i ∈ T, factor i.1) * wave q) := by
  classical
  induction T using Finset.induction_on generalizing q with
  | empty => simpa only [Finset.prod_empty, one_mul] using h q hq
  | @insert i T hi ih =>
    have hs := ht i (Finset.mem_insert_self _ _)
    have hi' := ih (fun j hj => ht j (Finset.mem_insert_of_mem hj))
    have hp : LocalCharge S (XY.evaluation i.1 * q) :=
      fun z w he => congrArg₂ (· * ·) (he _ hs) (hq z w he)
    have hm : LocalCharge S (XY.evaluation i.1 / q) :=
      fun z w he => congrArg₂ (· / ·) (he _ hs) (hq z w he)
    rw [Finset.prod_insert hi, factor_step, factor_step]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
      abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    exact add_le_add (mul_le_mul_of_nonneg_left (hi' q hq) (by norm_num))
      (mul_le_mul_of_nonneg_left
        ((abs_add_le _ _).trans (add_le_add (hi' _ hp) (hi' _ hm))) (by norm_num))

theorem compare_focus {M N : JointTest V →ₗ[ℝ] ℝ} (S : Finset V)
    (h : ∀ q, LocalCharge S q → |M (wave q)| ≤ N (wave q)) (n : ℕ) :
    |M (focus S n)| ≤ N (focus S n) := by
  simpa only [wave_one, mul_one, focus] using compare_product h (S ×ˢ Finset.range n)
    (fun _ hi => (Finset.mem_product.mp hi).1) 1 (fun _ _ _ => rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure
end
