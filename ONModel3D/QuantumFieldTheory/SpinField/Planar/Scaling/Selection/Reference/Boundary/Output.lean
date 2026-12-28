module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Boundary.Solve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Boundary.Equation
import Mathlib.Tactic.Positivity

/-! Joint linear choice of the initial adjustment and of the entire
tower. Scaling the output back gives the actual layer equations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Boundary

variable {m : ℕ} {𝕜 : Type*} [NontriviallyNormedField 𝕜] {V E : Fin (m+1) → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace 𝕜 (V i)]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    {D : Chain 𝕜 V E} {ρ : 𝕜} {C : ℝ}

/-- Conversion between the actual tower and the weighted coordinates. -/
def scale (ρ : 𝕜) : (∀ i, V i) →ₗ[𝕜] (∀ i, V i) where
  toFun x i := ρ ^ i.val • x i
  map_add' x y := by ext i; simp [smul_add]
  map_smul' c x := by ext i; simp [smul_comm c]

theorem scale_inv (hr : ρ ≠ 0) (a : ∀ i, V i) : scale ρ (scale ρ⁻¹ a) = a := by
  ext i
  change ρ ^ i.val • ρ⁻¹ ^ i.val • a i = _
  rw [inv_pow, smul_inv_smul₀ (pow_ne_zero _ hr)]

/-- Joint bound for the initial adjustment and the weighted layer array. -/
def budget (C : ℝ) := max (price C + C) ((C+1) * price C)

namespace Stable

variable [∀ i, CompleteSpace (V i)] [∀ i, CompleteSpace (E i)]
    (h : Stable D ρ C)

def joint : (∀ i, V i) →ₗ[𝕜] E 0 × (∀ i, V i) :=
  ((D.adjust ρ 0).comp (LinearMap.id.prod h.solve.toLinearMap)).prod
    (D.rebuild.comp h.solve.toLinearMap)

theorem joint_le (a : ∀ i, V i) : ‖h.joint a‖ ≤ budget C * ‖a‖ := by
  have hh := h.bound a (h.fixed a)
  have hn : 0 ≤ price C := by
    have := h.gain_nonneg
    unfold price
    positivity
  have hc := h.nonneg
  rw [norm_prod_le_iff]
  constructor
  · change ‖(h.solve a).1 0 - D.Q 0 (D.feed ρ 0 (a, h.solve a))‖ ≤ _
    rw [Chain.feed_zero]
    refine (norm_sub_le _ _).trans ?_
    have hq := (norm_le_pi_norm (h.solve a).1 0).trans ((norm_fst_le _).trans hh)
    have hu := ((D.Q 0).le_opNorm _).trans (mul_le_mul (h.read 0)
      (norm_le_pi_norm a 0) (norm_nonneg _) hc)
    refine (add_le_add hq hu).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · have hm : 0 ≤ budget C := le_trans (by positivity : 0 ≤ price C + C) (le_max_left _ _)
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hm (norm_nonneg _))).mpr fun i => ?_
    change ‖D.S i ((h.solve a).1 i) + ((h.solve a).2 i : V i)‖ ≤ _
    have hq := (norm_le_pi_norm (h.solve a).1 i).trans ((norm_fst_le _).trans hh)
    have hu := (norm_le_pi_norm (h.solve a).2 i).trans ((norm_snd_le _).trans hh)
    refine (norm_add_le _ _).trans ?_
    rw [Submodule.norm_coe]
    refine (add_le_add (((D.S i).le_opNorm _).trans
      (mul_le_mul (h.insert i) hq (norm_nonneg _) hc)) hu).trans ?_
    rw [← add_one_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

def output : (∀ i, V i) →L[𝕜] E 0 × (∀ i, V i) :=
  h.joint.mkContinuous (budget C) h.joint_le

theorem output_bound (a : ∀ i, V i) : ‖h.output a‖ ≤ budget C * ‖a‖ :=
  h.joint_le a

theorem solves (a : ∀ i, V i) :
    D.Solves (scale ρ a) (h.output a).1 (scale ρ (h.output a).2) :=
  Chain.solves (h.fixed a) h.unit

/-- The endpoint conditions in the original units, including the
uniform bound at every intermediate layer. -/
theorem original (a : ∀ i, V i) :
    let w := h.output (scale ρ⁻¹ a)
    D.Solves a w.1 (scale ρ w.2) ∧
    ‖w.1‖ ≤ budget C * ‖scale ρ⁻¹ a‖ ∧
    ∀ i, ‖scale ρ w.2 i‖ ≤ ‖ρ‖ ^ i.val * (budget C * ‖scale ρ⁻¹ a‖) := by
  let w := h.output (scale ρ⁻¹ a)
  have hw : ‖w‖ ≤ budget C * ‖scale ρ⁻¹ a‖ := h.output_bound _
  refine ⟨?_, (norm_fst_le _).trans hw, fun i => ?_⟩
  · simpa only [scale_inv h.unit] using h.solves (scale ρ⁻¹ a)
  · change ‖ρ ^ i.val • w.2 i‖ ≤ _
    rw [norm_smul, norm_pow]
    exact mul_le_mul_of_nonneg_left
      ((norm_le_pi_norm w.2 i).trans ((norm_snd_le _).trans hw)) (by positivity)

end Stable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Boundary
