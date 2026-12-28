module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Boundary.Feedback
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Residuals in the two-ended problem, conjugated by the depth
weights. One factor of the weight is spent between successive layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Response

open Boundary

variable {m : ℕ} {𝕜 : Type*} [NontriviallyNormedField 𝕜] {V : Fin (m+1) → Type*}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace 𝕜 (V i)] {B : Type*}

def raw (U : B → V 0) (T : ∀ j : Fin m, V j.castSucc → V j.succ)
    (x : B × (∀ i, V i)) : ∀ i, V i :=
  Fin.cases (U x.1) (fun j => T j (x.2 j.castSucc))

def weighted (ρ : 𝕜) (U : B → V 0) (T : ∀ j : Fin m, V j.castSucc → V j.succ)
    (x : B × (∀ i, V i)) : ∀ i, V i :=
  scale ρ⁻¹ (raw U T (x.1, scale ρ x.2))

variable {ρ : 𝕜} {U : B → V 0} {T : ∀ j : Fin m, V j.castSucc → V j.succ}
  {x y : B × (∀ i, V i)} {a r δ : ℝ}

theorem weighted_zero : weighted ρ U T x 0 = U x.1 := by
  simp [weighted, raw, scale]

theorem weighted_succ (j : Fin m) : weighted ρ U T x j.succ =
    ρ⁻¹ ^ j.succ.val • T j (scale ρ x.2 j.castSucc) := by
  simp [weighted, scale, raw]

theorem cancel {i : Fin (m+1)} {v : V i} (hρ : ρ ≠ 0)
    (hv : ‖v‖ ≤ ‖ρ‖ ^ i.val * a) : ‖ρ⁻¹ ^ i.val • v‖ ≤ a := by
  rw [norm_smul, norm_pow, norm_inv, inv_pow]
  exact (inv_mul_le_iff₀ (pow_pos (norm_pos_iff.mpr hρ) _)).mpr hv

variable [NormedAddCommGroup B]

theorem scaled (ρ : 𝕜) (x : B × (∀ i, V i)) (i : Fin (m+1)) :
    ‖scale ρ x.2 i‖ ≤ ‖ρ‖ ^ i.val * ‖x‖ := by
  change ‖ρ ^ i.val • x.2 i‖ ≤ _
  rw [norm_smul, norm_pow]
  exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ _).trans (norm_snd_le _))
    (pow_nonneg (norm_nonneg _) _)

theorem within (hs : ‖ρ‖ ≤ 1) (hx : ‖x‖ ≤ r) (i : Fin (m+1)) :
    ‖scale ρ x.2 i‖ ≤ r :=
  (scaled ρ x i).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) hs)).trans hx)

/-- Both the linear and nonlinear residuals can be estimated in
unweighted local norms. -/
theorem lipschitz (hρ : ρ ≠ 0) (hs : ‖ρ‖ ≤ 1) (hd : 0 ≤ δ)
    (hu : ∀ b, ‖b‖ ≤ r → ∀ c, ‖c‖ ≤ r → ‖U b - U c‖ ≤ δ * ‖b-c‖)
    (ht : ∀ j : Fin m, ∀ b, ‖b‖ ≤ r → ∀ c, ‖c‖ ≤ r →
      ‖T j b - T j c‖ ≤ ‖ρ‖ * δ * ‖b-c‖) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖weighted ρ U T x - weighted ρ U T y‖ ≤ δ * ‖x-y‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hd (norm_nonneg _))).mpr fun i => ?_
  rw [Pi.sub_apply]
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [weighted_zero, weighted_zero]
    exact (hu _ ((norm_fst_le _).trans hx) _ ((norm_fst_le _).trans hy)).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le (x-y)) hd)
  · rw [weighted_succ, weighted_succ, ← smul_sub]
    refine cancel hρ ((ht j _ (within hs hx _) _ (within hs hy _)).trans ?_)
    have he := scaled ρ (x-y) j.castSucc
    rw [Prod.snd_sub, map_sub, Pi.sub_apply] at he
    refine (mul_le_mul_of_nonneg_left he (mul_nonneg (norm_nonneg _) hd)).trans ?_
    rw [Fin.val_succ, Fin.val_castSucc, pow_succ]
    exact le_of_eq (by ring)

/-- Only the microscopic term contributes at the origin. -/
theorem origin (ρ : 𝕜) (U : B → V 0) (ht : ∀ j, T j 0 = 0) :
    ‖weighted ρ U T 0‖ ≤ ‖U 0‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [weighted_zero]
    exact le_rfl
  · rw [weighted_succ]
    simp [ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Response
