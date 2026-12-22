module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Mass

/-! Coarse-to-fine induction for the unnormalized screening masses. The argument admits any initial mass, including zero, and uses the actual inner box-sum ratios. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long

open Budget Filter Finset
open scoped ENNReal
variable {X : ℕ → ℝ} {C A B ξ ε τ : ℝ} {j k v ℓ D : ℕ}
    {P : ℕ → ℝ≥0∞} {M : ℝ≥0∞}

def powers (P : ℕ → ℝ≥0∞) (D ℓ j : ℕ) :=
  ∑ t ∈ Ico ℓ (j+1), ENNReal.ofReal ((2:ℝ)^(-(t:ℝ))) * P (j-t-D)

theorem powers_le (hX : ∀ n, 0 < X n) (hg : Growth (dyadicLog X) C)
    (hξ : 0 < ξ) (hA : 0 ≤ A) (hjv : j ≤ v) (hℓ : 0 < ℓ) (D : ℕ)
    (h : ∀ h < j, P h ≤ ENNReal.ofReal (2*A*profile X v ξ ℓ h)*M) :
    powers P D ℓ j ≤ ENNReal.ofReal (2*A*(shellTail C ξ D ℓ * profile X v ξ ℓ j)) * M := by
  have hp (t : ℕ) : 0 ≤ (2:ℝ)^(-(t:ℝ)) * profile X v ξ ℓ (j-t-D) :=
    mul_nonneg (by positivity) (profile_pos hX ..).le
  refine le_trans ?_ (mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (sum_shell_le hX hg hξ hjv D ℓ) (by positivity : 0 ≤ 2*A))) M)
  rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg
    (fun t _ => mul_nonneg (by positivity : 0 ≤ 2*A) (hp t)),Finset.sum_mul]
  refine Finset.sum_le_sum fun t ht => ?_
  have hv := mem_Ico.mp ht
  refine (mul_le_mul_right (h (j-t-D) (by omega)) _).trans_eq ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),mul_left_comm]

def Recurrence (X : ℕ → ℝ) (A B ξ ε : ℝ) (v k D : ℕ)
    (M : ℝ≥0∞) (P : ℕ → ℝ≥0∞) :=
  ∀ j ≤ k, P j ≤ ENNReal.ofReal (A * profile X v ξ (delay ξ k) j) * M +
    ENNReal.ofReal (markCost B ε k) * powers P D (delay ξ k) j

theorem Recurrence.bound (h : Recurrence X A B ξ ε v k D M P)
    (hX : ∀ n, 0 < X n) (hg : Growth (dyadicLog X) C)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hξ : 0 < ξ) (hkv : k ≤ v)
    (hℓ : 0 < delay ξ k) (hm : markCost B ε k * shellTail C ξ D (delay ξ k) ≤ 1/2)
    (hj : j ≤ k) : P j ≤ ENNReal.ofReal (2*A*profile X v ξ (delay ξ k) j)*M := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have ht := powers_le hX hg hξ hA (hj.trans hkv) hℓ D
      (fun u hu => ih u hu (hu.le.trans hj))
    refine (h j hj).trans ((add_le_add le_rfl (mul_le_mul_right ht _)).trans ?_)
    have hp := profile_pos hX v ξ (delay ξ k) j
    have hu : markCost B ε k *
        (2*A * (shellTail C ξ D (delay ξ k) * profile X v ξ (delay ξ k) j)) ≤
        A * profile X v ξ (delay ξ k) j := by
      linarith only [mul_le_mul_of_nonneg_right hm
        (mul_nonneg hA hp.le)]
    rw [← mul_assoc,← ENNReal.ofReal_mul (markCost_nonneg hB _ _)]
    refine (add_le_add le_rfl (mul_le_mul_left (ENNReal.ofReal_le_ofReal hu) M)).trans_eq ?_
    rw [← add_mul,← ENNReal.ofReal_add (by positivity) (by positivity),← two_mul,← mul_assoc]

theorem recurrence_close (hX : ∀ n, 0 < X n) (hg : Growth (dyadicLog X) C)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hξ : 0 < ξ) (ht : 4*ξ ≤ τ)
    (he : ε < ξ^2) (D : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ {v : ℕ} {M R : ℝ≥0∞} {P : ℕ → ℝ≥0∞}, k ≤ v →
      Recurrence X A B ξ ε v k D M P →
      R ≤ ENNReal.ofReal ((2:ℝ)^(-(1-τ/2)*k)) * M + P k →
      R ≤ ENNReal.ofReal ((2:ℝ)^(τ*k)*rootMass X v k) * M := by
  filter_upwards [eventually_delay hξ 0,eventually_markCost hξ he hB C D,
    eventually_close hX hg hξ ht hA] with n hn hm hc
  intro u m r p hu h hr
  have hp := profile_pos hX u ξ (delay ξ n) n
  refine hr.trans ((add_le_add le_rfl (h.bound hX hg hA hB hξ hu hn hm le_rfl)).trans ?_)
  rw [← add_mul,← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hc u hu)) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long
end
