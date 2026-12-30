module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer.Reflect
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A diagonal bound on a dense set for one symmetric operator gives a bound on its norm. No uniform constant on the test set is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut

open scoped InnerProductSpace

/-- Geometric decay at rate `q`, allowing the prefactor to depend on the sequence. -/
def Decay {X : Type*} [NormedAddCommGroup X] (q : ℝ) (x : ℕ → X) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖x n‖ ≤ C * q^n

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : E →L[ℝ] E} {q : ℝ} {x : E}

def Symmetric (A : E →L[ℝ] E) : Prop := ∀ x y, ⟪A x,y⟫_ℝ = ⟪x,A y⟫_ℝ

theorem Symmetric.pair (ha : Symmetric A) (m n : ℕ) (x y : E) :
    ⟪(A^m) x,(A^n) y⟫_ℝ = ⟪x,(A^(m+n)) y⟫_ℝ := by
  induction m generalizing n with
  | zero => rw [pow_zero,zero_add]; rfl
  | succ m ih =>
    rw [pow_succ']
    change ⟪A ((A^m) x),(A^n) y⟫_ℝ = _
    rw [ha,show A ((A^n) y) = (A^(n+1)) y by rw [pow_succ']; rfl,ih,
      show m + (n+1) = m+1+n by omega]

theorem Symmetric.estimate (ha : Symmetric A) (hq : 0 < q)
    (hx : Decay q fun n => ⟪x,(A^n) x⟫_ℝ) : ‖A x‖ ≤ q * ‖x‖ := by
  obtain ⟨C,hC,hx⟩ := hx
  let u (n : ℕ) := (q^n)⁻¹ • (A^n) x
  have hu : ∃ B : ℝ, ∀ m, ‖u m‖ ≤ B := by
    refine ⟨Real.sqrt C,fun m => ?_⟩
    have hm : ‖(A^m) x‖^2 ≤ C * (q^m*q^m) := by
      have h := hx (m+m)
      dsimp only at h
      rwa [← ha.pair,real_inner_self_eq_norm_sq,Real.norm_of_nonneg (sq_nonneg _),pow_add] at h
    rw [show u m = _ • _ from rfl,norm_smul_of_nonneg (by positivity),
      inv_mul_le_iff₀ (pow_pos hq _)]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow,Real.sq_sqrt hC,pow_two (q^m),mul_comm _ C]
    exact hm
  have he (n) : u (n+1) = q⁻¹ • A (u n) := by
    unfold u
    rw [pow_succ,pow_succ',map_smul,smul_smul,mul_inv,mul_comm]
    rfl
  have hs (m n) : ⟪u (m+1),u n⟫_ℝ = ⟪u m,u (n+1)⟫_ℝ := by
    have h (v w : E) : ⟪q⁻¹ • A v,w⟫_ℝ = ⟪v,q⁻¹ • A w⟫_ℝ := by
      rw [real_inner_smul_left,real_inner_smul_right,ha]
    rw [he m,he n]
    exact h _ _
  have h := Stress.Insertion.Radial.Buffer.orbit_bound u hu hs 1
  rw [he,show u 0 = x by simp [u],norm_smul_of_nonneg (inv_pos.mpr hq).le,
    inv_mul_le_iff₀ hq] at h
  exact h

theorem Symmetric.norm_le (ha : Symmetric A) (hq : 0 < q) {s : Set E} (hd : Dense s)
    (hx : ∀ x ∈ s, Decay q fun n => ⟪x,(A^n) x⟫_ℝ) : ‖A‖ ≤ q := by
  have hc : IsClosed {x : E | ‖A x‖ ≤ q*‖x‖} := isClosed_le (by fun_prop) (by fun_prop)
  have hs : s ⊆ {x : E | ‖A x‖ ≤ q*‖x‖} := fun x h => ha.estimate hq (hx x h)
  exact ContinuousLinearMap.opNorm_le_bound _ hq.le fun x => closure_minimal hs hc (hd x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut
end
