module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Grid

/-! Square sum on a block with one fixed anchor cell and a fixed assignment
of expanded displacements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine

open Finset Cumulant.Count

variable {ι : Type} [DecidableEq ι] [Fintype ι] {R n k : ℕ} {b ρ : ℝ}
  {D T U : Finset ι} {z : ι → Site} {d : ι → ℕ} {f : (ι → Site) → ℝ}

theorem Data.block (h : Data n R b ρ D d z f) (a : ι) {X : Finset (ι → Site)} {g : Site}
    (hf : ∀ x ∈ X, End D d z f x T U)
    (hs : ∀ x ∈ X, Slice R k (shifted x z U))
    (hc : ∀ x ∈ X, Cumulant.Count.cell (8*R) k (shifted x z U a) = g) :
    ∑ x ∈ X, (mixed D f x z)^2 ≤ allot n (Fintype.card ι) (2^k) R D d ^ 2 := by
  classical
  rcases X.eq_empty_or_nonempty with he | ⟨y,hy⟩
  · rw [he,sum_empty]; exact sq_nonneg _
  have he := hf y hy
  have hsl := hs y hy
  have hl := width_one h.radius hsl.index
  have hm : 2 ≤ (n:ℝ)^20 := (by linarith [h.budget.base] : (2:ℝ) ≤ n).trans
    (le_self_pow₀ (by linarith [h.budget.base]) (by norm_num))
  have hd (i : ι) (hi : i ∈ T) : 1 ≤ d i ∧ 1 ≤ width R k/d i := by
    have h₁ := (h.side i (he.rest hi)).1
    exact ⟨h₁,(one_le_div (by positivity)).mpr (by linarith [he.side hsl i hi])⟩
  let Y := X.image fun x => shifted x z U
  have hx : ∀ w ∈ Y, ∀ i c, |(w i c:ℝ) - corner R k g c| ≤ 32*width R k := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    exact (hs _ hx).center h.radius (hc _ hx)
  have ha : ∀ w ∈ Y, ∀ V ⊆ T, Across ((n:ℝ)^20) (width R k) (shifted w z V) := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    exact (hf _ hx).across (hs _ hx) (fun i hi c => (h.step i hi c).2) hm
  have hb := box_sum (F := fun _ => f) h.budget (le_trans (by norm_num) h.order) h.size hl hd
    (fun i hi => h.step i (he.rest hi)) hx (fun _ _ => h.point _ hl (width_le _ _)) ha
  rw [sum_image (shift_inj z U).injOn] at hb
  have hR : 0 < (R:ℝ) := by exact_mod_cast h.radius
  refine le_trans ?_ (cost_le h.budget.base hR h.base (q := 2^k) (one_le_pow₀ (by norm_num))
    h.exponent h.order he.rest (fun i hi => (h.side i hi).1) (he.discard hsl
      (fun i hi => (h.side i hi).1)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun x hx' => ?_
  rw [← sq_abs,← sq_abs (mixed T _ _ _),← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ((hf _ hx').term.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (card_le_univ _)) (abs_nonneg _))) 2

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end
