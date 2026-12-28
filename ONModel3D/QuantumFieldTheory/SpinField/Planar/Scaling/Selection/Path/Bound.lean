module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Flow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The meeting estimate and the two reference defects enter separately.
The moving coefficient errors are paid through the length of the control. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Flow

open Set

variable {k : ℕ} {C w d L ρ : ℝ}

private theorem source_le {D : ℝ} (hC : 0 ≤ C) (hd : 0 ≤ d) (hD : 0 ≤ D)
    (hL : 0 ≤ L) (hL' : L ≤ 1) :
    C * (L ^ (k+1) + w ^ 2) + C * (D + C * d + L ^ k + w ^ 2) * L ≤
      (2 * C + C ^ 2) * (w ^ 2 + L ^ (k+1)) + (2 * C + C ^ 2) * L * (d + D) := by
  have hm := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg w) hL') hC
  have ha := mul_nonneg (sq_nonneg C) (add_nonneg (sq_nonneg w) (pow_nonneg hL (k+1)))
  have hp : L ^ (k+1) = L ^ k * L := pow_succ _ _
  rw [hp] at ha ⊢
  linarith only [hm, ha, mul_nonneg (mul_nonneg hC hL) hd,
    mul_nonneg (mul_nonneg hC hL) hD, mul_nonneg (mul_nonneg (sq_nonneg C) hL) hD]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ → Type*} [∀ r, NormedAddCommGroup (T r)] [∀ r, NormedSpace ℝ (T r)]
    {P : Flow E T}

theorem Bounds.table_bound (h : P.Bounds k C w d L ρ) (hC : 0 ≤ C)
    (hd : 0 ≤ d) (hL : L ≤ 1) :
    Table k (2 * C + C ^ 2) w d L ρ P.discrepancy (P.drift.actual 0) (P.drift.reference 1) := by
  let M := 2 * C + C ^ 2
  let A := C * (P.discrepancy + C * d + L ^ k + w ^ 2)
  let S := M * (w ^ 2 + L ^ (k+1)) + M * L * (d + P.discrepancy)
  have hl := h.curve.nonneg
  have hD := h.nonneg
  have hA : 0 ≤ A := by unfold A; positivity
  have hM : C ≤ M := by unfold M; linarith only [hC, sq_nonneg C]
  have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  have hstart (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) :
      (P.table r).gap P.v 0 + P.drift.gap P.v 0 + A * L ≤ S := by
    have hv := h.curve.bound (left_mem_Icc.mpr zero_le_one)
    have he := (h.meet r hr).trans (mul_le_mul_of_nonneg_left
      (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hv (k+1)) le_rfl) hC)
    rw [show P.drift.gap P.v 0 = ‖P.drift.actual (P.v 0)‖ by rw [Row.gap, h.zero, sub_zero]]
    exact (add_le_add he le_rfl).trans (source_le hC hd hD hl hL)
  have hi (r : ℝ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      0 ≤ ∫ u in (0 : ℝ)..t, (P.table r).gap P.v u :=
    intervalIntegral.integral_nonneg_of_forall ht.1 fun _ => norm_nonneg _
  obtain ⟨B, hb⟩ := h.bounded
  refine ⟨P.drift.actual ∘ P.v, P.drift.reference, fun r => (P.table r).gap P.v, B,
    by rw [Function.comp_apply, h.curve.finish], rfl, h.lub,
    fun r hr => (h.rows r hr).continuous h.curve, ?_, ?_, ?_⟩
  · intro r hr t ht
    exact ⟨norm_nonneg _, (norm_sub_le _ _).trans (hb r hr t ht)⟩
  · intro r hr s hs t ht
    have hs' : s ∈ Ioc (0 : ℝ) 1 := ⟨hs.1, hs.2.le.trans hr.2⟩
    have hf (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : (P.table r).defect P.v u ≤ A :=
      (le_add_of_nonneg_right (show 0 ≤ P.drift.defect P.v u from norm_nonneg _)).trans
        (h.defect_bound hC hr hu)
    have he := (h.rows r hr).compare h.curve ((h.rows s hs').continuous h.curve)
      hA hf (h.loss r hr s hs) ht
    change (P.table r).gap P.v t ≤ S + M * d +
      M * L / (r - s) * (∫ u in (0 : ℝ)..t, (P.table s).gap P.v u)
    apply he.trans
    refine add_le_add (add_le_add ?_ ((h.residue r hr).trans
      (mul_le_mul_of_nonneg_right hM hd))) (mul_le_mul_of_nonneg_right ?_ (hi s t ht))
    · linarith only [hstart r hr, show 0 ≤ P.drift.gap P.v 0 from norm_nonneg _]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hM hl) (sub_nonneg.mpr hs.2.le)
  intro t ht
  have hf (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : P.drift.defect P.v u ≤ A :=
    (le_add_of_nonneg_left (show 0 ≤ (P.table 1).defect P.v u from norm_nonneg _)).trans
      (h.defect_bound hC h1 hu)
  have he := h.along.compare h.curve ((h.rows 1 h1).continuous h.curve) hA hf h.last ht
  change P.drift.gap P.v t ≤ S + ρ * d + M * L * (∫ u in (0 : ℝ)..t, (P.table 1).gap P.v u)
  refine he.trans (add_le_add (add_le_add ?_ h.small)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM hl) (hi 1 t ht)))
  linarith only [hstart 1 h1, show 0 ≤ (P.table 1).gap P.v 0 from norm_nonneg _]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Flow
