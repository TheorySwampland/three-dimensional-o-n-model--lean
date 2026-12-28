module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Boundary.Update
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Uniform estimates for the two sweep directions. Low coordinates gain
one factor of the scale weight. The other direction gains this factor
only on its transverse input, since the complementary lift is bounded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Boundary

variable {m : ℕ} {𝕜 : Type*} [NontriviallyNormedField 𝕜] {V E : Fin (m+1) → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace 𝕜 (V i)]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]

/-- No estimate on the transfer of a general low representative is used. -/
structure Bounds (D : Chain 𝕜 V E) (ρ : 𝕜) (C : ℝ) : Prop where
  one : 1 ≤ C
  unit : ρ ≠ 0
  small : ‖ρ‖ ≤ 1
  read : ∀ i, ‖D.Q i‖ ≤ C
  insert : ∀ i, ‖D.S i‖ ≤ C
  lift : ∀ i, ‖D.B i‖ ≤ C
  back : ∀ j, ‖D.R j‖ ≤ C
  transverse : ∀ j x, D.Q j.castSucc x = 0 →
    ‖D.A j x‖ ≤ C * ‖ρ‖ ^ 3 * ‖x‖

def gain (C : ℝ) := C * (1 + C ^ 2) + 2 * C

namespace Chain

variable (D : Chain 𝕜 V E)

def cost (ρ : 𝕜) (a : ∀ i, V i) (x : D.State) : ℝ :=
  ‖x.1‖ + ‖ρ‖ * ‖x‖ + ‖a‖

theorem cost_nonneg (ρ : 𝕜) (a : ∀ i, V i) (x : D.State) : 0 ≤ D.cost ρ a x := by
  unfold cost
  positivity

end Chain

namespace Bounds

variable {D : Chain 𝕜 V E} {ρ : 𝕜} {C : ℝ} (h : Bounds D ρ C)
    (a : ∀ i, V i) (x : D.State)

include h

theorem nonneg : 0 ≤ C := zero_le_one.trans h.one

theorem gain_nonneg : 0 ≤ gain C := by
  have := h.nonneg
  unfold gain
  positivity

omit h in
theorem cost_low : ‖x.1‖ ≤ D.cost ρ a x := by
  unfold Chain.cost
  exact (le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans
    (le_add_of_nonneg_right (norm_nonneg _))

private theorem part (j : Fin m) :
    ‖ρ⁻¹ • D.A j (x.2 j.castSucc : V j.castSucc)‖ ≤ C * (‖ρ‖ * ‖x‖) := by
  have ht := h.transverse j (x.2 j.castSucc) (x.2 j.castSucc).property
  have hl := (norm_le_pi_norm x.2 j.castSucc).trans (norm_snd_le x)
  have hp : 0 < ‖ρ‖ := norm_pos_iff.mpr h.unit
  rw [norm_smul, norm_inv]
  refine (mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr hp.le)).trans ?_
  rw [Submodule.norm_coe]
  calc ‖ρ‖⁻¹ * (C * ‖ρ‖ ^ 3 * ‖x.2 j.castSucc‖)
      _ = C * (‖ρ‖ * (‖ρ‖ * ‖x.2 j.castSucc‖)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (norm_nonneg _) h.small).trans hl) hp.le) h.nonneg

theorem feed (i : Fin (m+1)) : ‖D.feed ρ i (a,x)‖ ≤ C * D.cost ρ a x := by
  have ha (k) : ‖a k‖ ≤ C * ‖a‖ :=
    (norm_le_pi_norm a k).trans (le_mul_of_one_le_left (norm_nonneg _) h.one)
  unfold Chain.cost
  rw [mul_add, mul_add]
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Chain.feed_zero]
    exact (ha 0).trans (le_add_of_nonneg_left
      (add_nonneg (mul_nonneg h.nonneg (norm_nonneg _)) (mul_nonneg h.nonneg
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)))))
  · rw [Chain.feed_succ]
    exact (norm_add_le _ _).trans (add_le_add ((h.part x j).trans
      (le_add_of_nonneg_left (mul_nonneg h.nonneg (norm_nonneg _)))) (ha _))

theorem adjust (i : Fin (m+1)) :
    ‖D.adjust ρ i (a,x)‖ ≤ (1 + C ^ 2) * D.cost ρ a x := by
  change ‖x.1 i - D.Q i (D.feed ρ i (a,x))‖ ≤ _
  rw [add_mul, one_mul, sq, mul_assoc]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_le_pi_norm x.1 i).trans (cost_low (ρ := ρ) a x))
    (((D.Q i).le_opNorm _).trans (mul_le_mul (h.read i) (h.feed a x i)
      (norm_nonneg _) h.nonneg)))

theorem low : ‖(D.step ρ a x).1‖ ≤ ‖ρ‖ * (gain C * D.cost ρ a x) := by
  have hg := h.gain_nonneg
  have hc := D.cost_nonneg ρ a x
  have hp : 0 ≤ ‖ρ‖ * (gain C * D.cost ρ a x) := by positivity
  apply (pi_norm_le_iff_of_nonneg hp).mpr
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [Chain.step_last, norm_zero] using hp
  rw [Chain.step_low, norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine ((D.R j).le_opNorm _).trans ((mul_le_mul (h.back j) (h.adjust a x j.succ)
    (norm_nonneg _) h.nonneg).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) h.nonneg)) hc

theorem high : ‖(D.step ρ a x).2‖ ≤ gain C * D.cost ρ a x := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg h.gain_nonneg (D.cost_nonneg ρ a x))).mpr
  intro i
  rw [← Submodule.norm_coe, Chain.step_high]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  have hl := ((D.B i).le_opNorm _).trans (mul_le_mul (h.lift i) (h.adjust a x i)
    (norm_nonneg _) h.nonneg)
  have hr := ((D.S i).le_opNorm _).trans (mul_le_mul (h.insert i)
    ((norm_le_pi_norm x.1 i).trans (cost_low (ρ := ρ) a x)) (norm_nonneg _) h.nonneg)
  refine (add_le_add (add_le_add hl (h.feed a x i)) hr).trans_eq ?_
  unfold gain
  ring

theorem step : ‖D.step ρ a x‖ ≤ gain C * D.cost ρ a x :=
  norm_prod_le_iff.mpr ⟨(h.low a x).trans
    (mul_le_of_le_one_left (mul_nonneg h.gain_nonneg (D.cost_nonneg ρ a x)) h.small),
    h.high a x⟩

theorem simple_cost : D.cost ρ a x ≤ 2 * ‖x‖ + ‖a‖ := by
  rw [Chain.cost, two_mul]
  exact add_le_add (add_le_add (norm_fst_le _) (mul_le_of_le_one_left (norm_nonneg _) h.small))
    le_rfl

theorem first : ‖D.step ρ a 0‖ ≤ gain C * ‖a‖ := by
  simpa only [Chain.cost, Prod.fst_zero, norm_zero, mul_zero, zero_add] using h.step a 0

theorem double : ‖D.step ρ 0 (D.step ρ 0 x)‖ ≤ 4 * gain C ^ 2 * ‖ρ‖ * ‖x‖ := by
  refine (h.step 0 _).trans ?_
  rw [Chain.cost, norm_zero, add_zero]
  have ht : D.cost ρ 0 x ≤ 2 * ‖x‖ := by simpa using h.simple_cost 0 x
  have he := mul_le_mul_of_nonneg_left ht h.gain_nonneg
  have hρ := norm_nonneg ρ
  refine (mul_le_mul_of_nonneg_left
    (add_le_add ((h.low 0 x).trans (mul_le_mul_of_nonneg_left he hρ))
      (mul_le_mul_of_nonneg_left ((h.step 0 x).trans he) hρ)) h.gain_nonneg).trans_eq ?_
  ring

end Bounds

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Boundary
