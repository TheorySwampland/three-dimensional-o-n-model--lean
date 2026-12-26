module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Elevate.Local
import Mathlib.Tactic

/-! The local Gaussian cost of a changed central variable, the two
leaf variables, and the drift. The inverse variance cancels for
the leaf variables by the cutoff estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elevate

open MeasureTheory Finset
open Four.Normal (radial)
open scoped ENNReal

open Four.Stream (Graph Profile Positive Center Branch)

variable {N : ℕ+} {V E : Type} [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {X : Finset V} {Y : Finset E} {s L : ℝ} {p : Profile N V E}

variable {e : E}

theorem center_loss (G : Graph N V E) (hL : 4 ≤ L) (X : Finset V)
    (hg : Good s L Y p) (he : e ∈ Y) (l : Bool) :
    (change G s L X Y p).1.2 (e,l) ^ 2 / (2 * G.β) ≤
      p.1.2 (e,l) ^ 2 / (2 * G.β) + 2 / G.β := by
  simp only [center, ite_eq_left he]
  have hβ := G.pos
  rw [div_le_iff₀ (by positivity : 0 < 2 * G.β), add_mul, div_mul_cancel₀ _ (by positivity),
    show 2 / G.β * (2 * G.β) = 4 by field_simp; ring]
  linarith only [center_cost hL (hg.1 e he l)]

theorem tip_loss (G : Graph N V E) (hs : 0 < s) (hs' : s ≤ 1) (hL : 4 ≤ L)
    (X : Finset V) (hp : Positive p) (hg : Good s L Y p) (he : e ∈ Y) (l o : Bool) :
    ((change G s L X Y p).2 ((e,o),l) ^ 2 + 1) / (2 * s) ≤
      (p.2 ((e,o),l) ^ 2 + 1) / (2 * s) + 8 := by
  simp only [tip, ite_eq_left he]
  rw [div_le_iff₀ (by positivity : 0 < 2 * s), add_mul, div_mul_cancel₀ _ (by positivity)]
  linarith only [leaf_cost hs hs' hL (hp.2 ((e,o),l)) (hg.2 e he o l)]

private theorem radius_cost (hL : 4 ≤ L) {R : ℝ} (hR : 0 < R) (h1 : R ≤ L) :
    L⁻¹ ^ 6 * R ^ 2 ≤ 1 := by
  obtain ⟨hx, hx'⟩ := inv_cutoff hL
  have hr : L⁻¹ * R ≤ 1 :=
    (mul_le_mul_of_nonneg_left h1 hx.le).trans_eq (inv_mul_cancel₀ (cutoff_pos hL).ne')
  have hp := pow_le_pow_of_le_one hx.le (show L⁻¹ ≤ 1 by linarith) (by decide : 2 ≤ 6)
  refine (mul_le_mul_of_nonneg_right hp (sq_nonneg R)).trans ?_
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg hx.le hR.le) hr

private theorem product_cost (hL : 4 ≤ L) {A B R : ℝ} (hB : B ^ 2 ≤ 1)
    (hA : B ^ 2 ≤ A ^ 2 + L⁻¹ ^ 6 / 2) (hR : 0 < R) (h1 : R ≤ L) :
    (B * (R + L⁻¹)) ^ 2 ≤ (A * R) ^ 2 + 4 := by
  rw [mul_pow, mul_pow]
  have hc := mul_le_mul_of_nonneg_left (center_cost hL h1) (sq_nonneg B)
  have ha := mul_le_mul_of_nonneg_right hA (sq_nonneg R)
  linarith only [hc, ha, hB, radius_cost hL hR h1]

theorem drift_loss (G : Graph N V E) (hs : 0 < s) (hs' : s ≤ 1) (hL : 4 ≤ L)
    (X : Finset V) (hp : Positive p) (hg : Good s L Y p) (he : e ∈ Y) (l o : Bool) :
    s * G.α (change G s L X Y p) l (e,o) ^ 2 / 2 ≤ s * G.α p l (e,o) ^ 2 / 2 + 2 := by
  let i := Leaf.corner G.u G.v (e,o)
  have hB := pow_le_one₀ (norm_nonneg _) (norm_A G (change G s L X Y p).1.1 i l) (n := 2)
  have h := product_cost hL hB (origin_upper G s hL X Y p i l) (hp.1 (e,l)) (hg.1 e he l)
  simp only [Stream.Graph.α, center, ite_eq_left he]
  unfold i at h
  linarith only [mul_le_mul_of_nonneg_left h hs.le, hs']

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elevate
end
