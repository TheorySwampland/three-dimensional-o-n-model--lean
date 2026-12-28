module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Response.Weight
import Mathlib.Tactic.Positivity

/-! The linear residual map for the first response and the forcing
created by the normalized comparison source. The latter has a separate
decay estimate from the small background at each level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Response

open Boundary

variable {m : ℕ} {𝕜 : Type*} [NontriviallyNormedField 𝕜] {V : Fin (m+1) → Type*}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace 𝕜 (V i)]
  {B : Type*} [NormedAddCommGroup B] [NormedSpace 𝕜 B]
  {ρ : 𝕜} {δ : ℝ} {J : B →L[𝕜] V 0}
  {H : ∀ j : Fin m, V j.castSucc →L[𝕜] V j.succ}

def change (ρ : 𝕜) (J : B →L[𝕜] V 0) (H : ∀ j : Fin m, V j.castSucc →L[𝕜] V j.succ) :
    B × (∀ i, V i) →ₗ[𝕜] (∀ i, V i) where
  toFun := weighted ρ J (fun j => H j)
  map_add' x y := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [weighted_zero]
    · simp [weighted_succ, smul_add]
  map_smul' c x := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [weighted_zero]
    · simp only [weighted_succ, Prod.smul_snd, map_smul, Pi.smul_apply, RingHom.id_apply]
      rw [smul_comm]

theorem change_bound (hρ : ρ ≠ 0) (hs : ‖ρ‖ ≤ 1) (hd : 0 ≤ δ) (hj : ‖J‖ ≤ δ)
    (hh : ∀ j, ‖H j‖ ≤ ‖ρ‖ * δ) (x : B × (∀ i, V i)) :
    ‖change ρ J H x‖ ≤ δ * ‖x‖ := by
  have hu (b c : B) : ‖J b - J c‖ ≤ δ * ‖b-c‖ := by
    rw [← map_sub]
    exact (J.le_opNorm _).trans (mul_le_mul_of_nonneg_right hj (norm_nonneg _))
  have ht (j : Fin m) (b c : V j.castSucc) :
      ‖H j b - H j c‖ ≤ ‖ρ‖ * δ * ‖b-c‖ := by
    rw [← map_sub]
    exact ((H j).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hh j) (norm_nonneg _))
  have hm : ‖change ρ J H x - change ρ J H 0‖ ≤ δ * ‖x-0‖ :=
    lipschitz (U := J) (T := fun j => H j) hρ hs hd (fun b _ c _ => hu b c)
      (fun j b _ c _ => ht j b c) (x := x) (y := 0) le_rfl (by simp)
  simpa only [map_zero, sub_zero] using hm

/-- The normalized target is subtracted at the microscopic end.
At later levels only the derivative difference acts on it. -/
def forcing (ρ : 𝕜) (H : ∀ j : Fin m, V j.castSucc →L[𝕜] V j.succ) :
    (∀ i, V i) →ₗ[𝕜] (∀ i, V i) where
  toFun y := scale ρ⁻¹ (Fin.cases (-y 0) (fun j => H j (y j.castSucc)))
  map_add' x y := by
    rw [← map_add]
    congr 1
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [add_comm]
  map_smul' c x := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem forcing_bound (hρ : ρ ≠ 0)
    (hh : ∀ j, ‖H j‖ ≤ ‖ρ‖ ^ j.succ.val * δ) (y : ∀ i, V i) :
    ‖forcing ρ H y‖ ≤ max 1 δ * ‖y‖ := by
  have h1 : 1 ≤ max 1 δ := le_max_left _ _
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · have hz : forcing ρ H y 0 = -y 0 := by simp [forcing, scale]
    rw [hz, norm_neg]
    exact (norm_le_pi_norm _ _).trans (le_mul_of_one_le_left (norm_nonneg _) h1)
  · have he : forcing ρ H y j.succ = ρ⁻¹ ^ j.succ.val • H j (y j.castSucc) := by
      simp [forcing, scale]
    rw [he]
    refine cancel hρ (((H j).le_opNorm _).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul ((hh j).trans (mul_le_mul_of_nonneg_left (le_max_right _ _)
      (pow_nonneg (norm_nonneg _) _))) (norm_le_pi_norm _ _) (norm_nonneg _) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Response
