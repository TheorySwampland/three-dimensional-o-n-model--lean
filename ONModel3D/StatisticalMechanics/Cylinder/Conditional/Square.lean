module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.RowTree
public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Integral
import Mathlib.Tactic

/-! On each sign orbit only the squared total hidden coordinate contributes to the conditional fluctuation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional

open Finset
open FixedCenter.Large.Sign (flip unit)
open Sign (axis)

variable {I : Type} {N : ℕ+}

def val (i : I) (σ : I → Spin N) (ε : I → ℤˣ) := bit i ε * axis σ i

def token (i j : I) (σ : I → Spin N) (ε : I → ℤˣ) := val i σ ε * val j σ ε

theorem spin_le (s : Spin N) (c : Fin N) : |s.val c| ≤ 1 := by
  simpa only [Real.norm_eq_abs, norm_eq_of_mem_sphere s] using
    (PiLp.norm_apply_le s.val c)

theorem val_le (i : I) (σ : I → Spin N) (ε : I → ℤˣ) : |val i σ ε| ≤ 1 := by
  rw [val, abs_mul, bit_abs, one_mul]
  exact spin_le _ _

theorem continuous_val (i : I) (ε : I → ℤˣ) :
    Continuous fun σ : I → Spin N => val i σ ε :=
  continuous_const.mul ((continuous_apply i).comp Sign.continuous_axis)

theorem val_local (i : I) (σ : I → Spin N) : Local (val i σ) {i} 1 :=
  ⟨val_le i σ, fun ε δ h => by rw [val, val, bit, bit, h i (mem_singleton_self _)]⟩

variable [Fintype I]

def total (σ : I → Spin N) (ε : I → ℤˣ) := ∑ i, val i σ ε

def along (c : Fin N) (σ : I → Spin N) := ∑ i, (σ i).val c

def visible (σ : I → Spin N) :=
  (∑ c ∈ univ.erase (0 : Fin N), along c σ ^ 2) / Fintype.card I

def sample (σ : I → Spin N) (ε : I → ℤˣ) := Radial.extensive (flip 0 ε σ)

theorem continuous_sample (ε : I → ℤˣ) : Continuous fun σ : I → Spin N => sample σ ε :=
  (Radial.continuous_extensive N I).comp (FixedCenter.Large.Sign.continuous_flip ε)

theorem continuous_along (c : Fin N) : Continuous (along (I := I) c) := by
  unfold along
  fun_prop

theorem continuous_total (ε : I → ℤˣ) : Continuous fun σ : I → Spin N => total σ ε :=
  continuous_finsetSum _ fun i _ => continuous_val i ε

theorem along_le (c : Fin N) (σ : I → Spin N) : |along c σ| ≤ Fintype.card I :=
  (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun _ _ => spin_le _ _).trans_eq (by simp))

theorem total_le (σ : I → Spin N) (ε : I → ℤˣ) : |total σ ε| ≤ Fintype.card I :=
  (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => val_le i σ ε).trans_eq (by simp))

theorem along_flip (σ : I → Spin N) (ε : I → ℤˣ) :
    along 0 (flip 0 ε σ) = total σ ε := by
  simp only [along, total, val, bit, axis, FixedCenter.Large.Sign.flip_hidden]

theorem along_other {c : Fin N} (hc : c ≠ 0) (σ : I → Spin N) (ε : I → ℤˣ) :
    along c (flip 0 ε σ) = along c σ := by
  simp only [along, FixedCenter.Large.Sign.flip_other ε σ _ hc]

theorem extensive_eq [Nonempty I] (σ : I → Spin N) :
    Radial.extensive σ = (∑ c, along c σ ^ 2) / Fintype.card I := by
  have hn : 0 < (Fintype.card I : ℝ) := by positivity
  have he (c : Fin N) : (∑ i, (σ i).val) c = along c σ := by
    exact map_sum (EuclideanSpace.proj (𝕜 := ℝ) c) (fun i => (σ i).val) _
  rw [Radial.extensive, Radial.square, PhaseDiagram.torusMean, norm_smul, mul_pow,
    Real.norm_of_nonneg (inv_nonneg.mpr hn.le), EuclideanSpace.real_norm_sq_eq]
  simp only [he]
  field_simp

theorem sample_eq [Nonempty I] (σ : I → Spin N) (ε : I → ℤˣ) :
    sample σ ε = total σ ε ^ 2 / Fintype.card I + visible σ := by
  rw [sample, extensive_eq, ← add_sum_erase _ _ (mem_univ (0:Fin N)), along_flip, add_div]
  exact congrArg (_ + ·) (congrArg (· / (Fintype.card I : ℝ)) (sum_congr rfl fun c hc =>
    congrArg (· ^ 2) (along_other (ne_of_mem_erase hc) σ ε)))

theorem sample_tokens [Nonempty I] (σ : I → Spin N) :
    sample σ = fun ε => (∑ x, ∑ y, token x y σ ε) / Fintype.card I + visible σ := by
  funext ε
  rw [sample_eq, total, sq, sum_mul]
  simp only [token, mul_sum]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional
end
