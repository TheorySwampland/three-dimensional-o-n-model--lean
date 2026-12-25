module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy.Prediction
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy.Site
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy.Zero
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The variance of a block average of the lattice spins, from the domination
and the total transverse spin of the pendants, critical-state/work/moderate.md,
section three, items 2 and 7. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy

open MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (mean_sub mean_add mean_const_mul mean_const mean_mono)

variable {N : ℕ+} {β C B s h κ : ℝ} {k : ℕ} {a b : Fin N}


theorem abs_term_le (hab : a ≠ b) (hs : 0 ≤ s) (hh : 0 ≤ h) (t : Spin N) :
    |h * t.val a + s * planar a b t| ≤ h + s := by
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg hh]
    exact mul_le_of_le_one_right hh (abs_value_le a t)
  · rw [abs_mul, abs_of_nonneg hs, abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact mul_le_of_le_one_right hs (planar_le_one hab t)

/-- The mean of the lattice spins over the torus has a small second moment. -/
theorem mean_full_sq_le (hab : a ≠ b) (hs : 0 ≤ s) (hh : 0 < h)
    (hκ : ∀ (u : Spin N) (b : Fin N), pull (fun _ => 0) b u = κ * u.val b) :
    mean (pendantAction (N := N) β (dyadicProjection k) a b s h)
        (fun σ => (κ * ((∑ x, site b x σ) / Fintype.card (DyadicTorus k))) ^ 2) ≤
      2 / (h * Fintype.card (DyadicTorus k)) + 72 * (h + s) ^ 2 := by
  let V : ℝ := Fintype.card (DyadicTorus k)
  have hV : 0 < V := Nat.cast_pos.mpr Fintype.card_pos
  let ψ (t : Spin N) : ℝ := h * t.val a + s * planar a b t
  have hψ : Continuous ψ :=
    ((continuous_value a).const_mul h).add ((continuous_planar a b).const_mul s)
  have he : pendantAction (N := N) β (dyadicProjection k) a b s h = common β ψ k :=
    pendantAction_eq β _ a b s h
  rw [he]
  have hH := continuous_common (β := β) (k := k) hψ
  have hA := Large.Response.continuous_action (N := N) β (dyadicProjection k)
  let S (η : DyadicTorus k → Spin N) : ℝ := (∑ x, pull ψ b (η x)) / V
  have hS : Continuous S := (continuous_finsetSum _ fun x _ =>
    (continuous_pull hψ b).comp (continuous_apply x)).div_const V
  let S' (σ : Vertex (DyadicTorus k) → Spin N) : ℝ := S fun x => σ (.inl x)
  have hS' : Continuous S' := hS.comp continuous_lattice
  let W (σ : Vertex (DyadicTorus k) → Spin N) : ℝ := bulk b σ / V
  have hW : Continuous W := (continuous_bulk b).div_const V
  have hp (x : DyadicTorus k) := mean_attach hA (fun _ : DyadicTorus k => hψ) hS x b
  have hsw : mean (common β ψ k) (fun σ => S' σ * W σ) =
      mean (common β ψ k) fun σ => S' σ ^ 2 := by
    have h1 := mean_combination hH Finset.univ (fun _ : DyadicTorus k => V⁻¹)
      (F := fun x σ => S' σ * (σ (.inr x)).val b) fun x =>
        hS'.mul ((continuous_value b).comp (continuous_apply (Sum.inr x)))
    have h2 := mean_combination hH Finset.univ (fun _ : DyadicTorus k => V⁻¹)
      (F := fun x σ => S' σ * pull ψ b (σ (.inl x))) fun x =>
        hS'.mul ((continuous_pull hψ b).comp (continuous_apply (Sum.inl x)))
    have h3 : (fun σ => S' σ * W σ) = fun σ : Vertex (DyadicTorus k) → Spin N =>
        ∑ x, V⁻¹ * (S' σ * (σ (.inr x)).val b) := by
      funext σ
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      simp only [W, bulk]
      ring
    have h4 : (fun σ => S' σ ^ 2) = fun σ : Vertex (DyadicTorus k) → Spin N =>
        ∑ x, V⁻¹ * (S' σ * pull ψ b (σ (.inl x))) := by
      funext σ
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      simp only [S', S]
      ring
    rw [h3, h4, h1, h2]
    exact Finset.sum_congr rfl fun x _ => congrArg (V⁻¹ * ·) (hp x)
  have hle : mean (common β ψ k) (fun σ => S' σ ^ 2) ≤ mean (common β ψ k) fun σ => W σ ^ 2 := by
    have h0 := mean_mono hH (F := fun _ => 0)
      (G := fun σ => W σ ^ 2 + (S' σ ^ 2 - 2 * (S' σ * W σ))) continuous_const
      ((hW.pow 2).add ((hS'.pow 2).sub ((hS'.mul hW).const_mul 2)))
      fun σ => by nlinarith [sq_nonneg (S' σ - W σ)]
    have h1 := mean_add (common β ψ k) (F := fun σ => W σ ^ 2)
      (G := fun σ => S' σ ^ 2 - 2 * (S' σ * W σ)) (hW.pow 2)
      ((hS'.pow 2).sub ((hS'.mul hW).const_mul 2)) hH
    have h2 := mean_sub (common β ψ k) (F := fun σ => S' σ ^ 2)
      (G := fun σ => 2 * (S' σ * W σ)) (hS'.pow 2) ((hS'.mul hW).const_mul 2) hH
    rw [mean_const hH, h1, h2, mean_const_mul, hsw] at h0
    linarith
  have hw : mean (common β ψ k) (fun σ => W σ ^ 2) ≤ 1 / (h * V) := by
    have h1 := mean_bulk_sq_le β (dyadicProjection k) s hab hh
    rw [he] at h1
    have h2 : (fun σ => W σ ^ 2) = fun σ : Vertex (DyadicTorus k) → Spin N =>
        (V ^ 2)⁻¹ * bulk b σ ^ 2 := by
      funext σ
      simp only [W]
      ring
    rw [h2, mean_const_mul, inv_mul_le_iff₀ (by positivity)]
    calc _ ≤ V / h := (le_div_iff₀ hh).mpr (by rw [mul_comm]; exact h1)
      _ = _ := by field_simp
  have hd (σ : Vertex (DyadicTorus k) → Spin N) :
      |κ * ((∑ x, site b x σ) / V) - S' σ| ≤ 6 * (h + s) := by
    have h1 : κ * ((∑ x, site b x σ) / V) - S' σ =
        (∑ x, (pull (fun _ => 0) b (σ (.inl x)) - pull ψ b (σ (.inl x)))) / V := by
      simp only [hκ, Finset.sum_sub_distrib, ← Finset.mul_sum, S', S, site]
      ring
    rw [h1, abs_div, abs_of_pos hV, div_le_iff₀ hV]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (g := fun _ => 6 * (h + s)) fun x _ => ?_).trans_eq ?_)
    · rw [abs_sub_comm]
      exact abs_pull_sub_le hψ (abs_term_le hab hs hh.le) _
    · rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      rfl
  have hcs : Continuous fun σ : Vertex (DyadicTorus k) → Spin N =>
      (κ * ((∑ x, site b x σ) / V)) ^ 2 :=
    (((continuous_finsetSum _ fun x _ => continuous_site b x).div_const V).const_mul κ).pow 2
  have hf := mean_mono hH (G := fun σ => 2 * S' σ ^ 2 + 72 * (h + s) ^ 2) hcs
    (((hS'.pow 2).const_mul 2).add continuous_const) fun σ => by
      have h1 := sq_le_sq' (abs_le.mp (hd σ)).1 (abs_le.mp (hd σ)).2
      nlinarith [sq_nonneg (κ * ((∑ x, site b x σ) / V) - 2 * S' σ)]
  have ha := mean_add (common β ψ k) (F := fun σ => 2 * S' σ ^ 2)
    (G := fun _ => 72 * (h + s) ^ 2) ((hS'.pow 2).const_mul 2) continuous_const hH
  rw [ha, mean_const_mul, mean_const hH] at hf
  refine hf.trans (add_le_add_left ?_ _)
  calc _ ≤ 2 * (1 / (h * V)) := mul_le_mul_of_nonneg_left (hle.trans hw) zero_le_two
    _ = _ := by ring

/-- The block averages have a small second moment. -/
theorem mean_block_sq_le (hC : 0 < C) (hD : Dominated β (fun t : Spin N => t.val b) C)
    (hab : a ≠ b) (hs : 0 ≤ s) (hh : 0 < h) (hκ1 : |κ| ≤ 1)
    (hκ : ∀ (u : Spin N) (b : Fin N), pull (fun _ => 0) b u = κ * u.val b)
    {K : DyadicTorus k → DyadicTorus k → ℝ} (x : DyadicTorus k) {g : DyadicTorus k × Fin 3 → ℝ}
    (hg : ∀ f, ∑ y, K x y * f y - (∑ y, f y) / Fintype.card (DyadicTorus k) = across g f)
    (hB : ∑ e, g e ^ 2 ≤ B) :
    mean (pendantAction (N := N) β (dyadicProjection k) a b s h)
        (fun σ => (κ * ∑ y, K x y * site b y σ) ^ 2) ≤
      24 * C * B + 4 / (h * Fintype.card (DyadicTorus k)) + 144 * (h + s) ^ 2 := by
  let ψ (t : Spin N) : ℝ := h * t.val a + s * planar a b t
  have hψ : Continuous ψ :=
    ((continuous_value a).const_mul h).add ((continuous_planar a b).const_mul s)
  have he : pendantAction (N := N) β (dyadicProjection k) a b s h = common β ψ k :=
    pendantAction_eq β _ a b s h
  have h1 := mean_slope_sq_le (k := k) hC hD (continuous_value b) hψ g
  have h2 := mean_full_sq_le (β := β) (k := k) hab hs hh hκ
  rw [he] at h2 ⊢
  have hH := continuous_common (β := β) (k := k) hψ
  have hc1 : Continuous fun σ : Vertex (DyadicTorus k) → Spin N =>
      (slope (fun t : Spin N => t.val b) g fun x => σ (.inl x)) ^ 2 :=
    ((continuous_slope (continuous_value b) g).comp continuous_lattice).pow 2
  have hc2 : Continuous fun σ : Vertex (DyadicTorus k) → Spin N =>
      (κ * ((∑ x, site b x σ) / Fintype.card (DyadicTorus k))) ^ 2 :=
    (((continuous_finsetSum _ fun x _ => continuous_site b x).div_const _).const_mul κ).pow 2
  have hc3 : Continuous fun σ : Vertex (DyadicTorus k) → Spin N =>
      (κ * ∑ y, K x y * site b y σ) ^ 2 :=
    ((continuous_finsetSum _ fun y _ => (continuous_site b y).const_mul _).const_mul κ).pow 2
  have hf := mean_mono hH (G := fun σ =>
      2 * (slope (fun t : Spin N => t.val b) g fun x => σ (.inl x)) ^ 2 +
        2 * (κ * ((∑ x, site b x σ) / Fintype.card (DyadicTorus k))) ^ 2) hc3
    ((hc1.const_mul 2).add (hc2.const_mul 2)) fun σ => by
      have h3 : ∑ y, K x y * site b y σ = slope (fun t : Spin N => t.val b) g
          (fun x => σ (.inl x)) + (∑ x, site b x σ) / Fintype.card (DyadicTorus k) := by
        rw [slope_eq, ← hg fun x => site b x σ, sub_add_cancel]
      have h4 : κ ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one κ).mpr hκ1
      rw [h3, mul_add]
      set p := slope (fun t : Spin N => t.val b) g fun x => σ (.inl x)
      set q := κ * ((∑ x, site b x σ) / Fintype.card (DyadicTorus k))
      have h5 : (κ * p) ^ 2 ≤ p ^ 2 := by
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) h4
      nlinarith [sq_nonneg (κ * p - q)]
  rw [mean_add _ (hc1.const_mul 2) (hc2.const_mul 2) hH, mean_const_mul, mean_const_mul] at hf
  have h6 := mul_le_mul_of_nonneg_left hB (show 0 ≤ 24 * C by positivity)
  have h7 : 4 / (h * Fintype.card (DyadicTorus k)) =
      2 * (2 / (h * (Fintype.card (DyadicTorus k) : ℝ))) := by ring
  rw [h7]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy
end
