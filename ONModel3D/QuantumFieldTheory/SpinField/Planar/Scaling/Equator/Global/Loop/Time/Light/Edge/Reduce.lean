module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Compress
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Tail
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Removing finitely many bits with a summed matrix element bound -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge

open Equator.Plane (Bit)
open scoped InnerProductSpace Matrix.Norms.L2Operator

variable {s t u : Finset Bit}

private theorem matrix_element_bound (htu : t ⊆ u)
    (M : Matrix (UniqueCFT.Entropy.Pattern t) (UniqueCFT.Entropy.Pattern t) ℂ)
    {x y : EuclideanSpace ℂ (UniqueCFT.Entropy.Pattern u)} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
    ‖⟪x, Wave.onRegion htu M y⟫_ℂ‖ ≤ ‖M‖ * a * b := by
  let L := Wave.onRegion htu M
  have hL : ‖L y‖ ≤ ‖M‖ * b := by
    have hn := L.le_opNorm y
    rw [show ‖L‖ = ‖M‖ from norm_onRegion htu M] at hn
    exact hn.trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
  calc
    _ ≤ ‖x‖ * ‖L y‖ := norm_inner_le_norm _ _
    _ ≤ a * (‖M‖ * b) := mul_le_mul hx hL (norm_nonneg _) ((norm_nonneg _).trans hx)
    _ = _ := by ring

private theorem one_error (htu : t ⊆ u) {i : Bit} (hi : i ∈ t)
    (M : Matrix (UniqueCFT.Entropy.Pattern t) (UniqueCFT.Entropy.Pattern t) ℂ)
    (N : Matrix (UniqueCFT.Entropy.Pattern (t.erase i)) (UniqueCFT.Entropy.Pattern (t.erase i)) ℂ) (hN : ‖N‖ ≤ ‖M‖)
    (he : average (htu hi) * Wave.onRegion htu M * average (htu hi) =
      Wave.onRegion ((Finset.erase_subset i t).trans htu) N * average (htu hi))
    (x y : EuclideanSpace ℂ (UniqueCFT.Entropy.Pattern u)) {a b : ℝ}
    (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b)
    (hdx : ‖average (htu hi) x - x‖ ≤ toll i * a)
    (hdy : ‖average (htu hi) y - y‖ ≤ toll i * b) :
    ‖⟪x, Wave.onRegion htu M y⟫_ℂ -
      ⟪x, Wave.onRegion ((Finset.erase_subset i t).trans htu) N y⟫_ℂ‖ ≤
        4 * ‖M‖ * a * b * toll i := by
  let P := average (htu hi)
  let L := Wave.onRegion htu M
  let R := Wave.onRegion ((Finset.erase_subset i t).trans htu) N
  have ha : 0 ≤ a := (norm_nonneg _).trans hx
  have hb : 0 ≤ b := (norm_nonneg _).trans hy
  have hi' := toll_nonneg i
  have hPx : ‖P x‖ ≤ a :=
    (P.le_opNorm x).trans ((mul_le_of_le_one_left (norm_nonneg _) (average_norm (htu hi))).trans hx)
  have hleft : ‖x - P x‖ ≤ toll i * a := by rwa [norm_sub_rev]
  have hright : ‖y - P y‖ ≤ toll i * b := by rwa [norm_sub_rev]
  have hstar : P.adjoint = P := average_star (htu hi)
  have hmid : ⟪P x, L (P y)⟫_ℂ = ⟪x, R (P y)⟫_ℂ := by
    calc
      _ = ⟪P.adjoint x, L (P y)⟫_ℂ := by rw [hstar]
      _ = ⟪x, P (L (P y))⟫_ℂ := P.adjoint_inner_left _ _
      _ = _ := congrArg (fun T : EuclideanSpace ℂ (UniqueCFT.Entropy.Pattern u) →L[ℂ]
        EuclideanSpace ℂ (UniqueCFT.Entropy.Pattern u) => ⟪x, T y⟫_ℂ) he
  let C := ‖M‖ * a * b * toll i
  have h₁ : ‖⟪x, L y⟫_ℂ - ⟪P x, L y⟫_ℂ‖ ≤ C := by
    rw [← inner_sub_left]
    exact (matrix_element_bound htu M hleft hy).trans_eq (by dsimp [C]; ring)
  have h₂ : ‖⟪P x, L y⟫_ℂ - ⟪P x, L (P y)⟫_ℂ‖ ≤ C := by
    rw [← inner_sub_right, ← map_sub]
    exact (matrix_element_bound htu M hPx hright).trans_eq (by dsimp [C]; ring)
  have h₃ : ‖⟪x, R (P y)⟫_ℂ - ⟪x, R y⟫_ℂ‖ ≤ C := by
    rw [← inner_sub_right, ← map_sub]
    refine (matrix_element_bound ((Finset.erase_subset i t).trans htu) N hx hdy).trans ?_
    calc
      _ ≤ ‖M‖ * a * (toll i * b) := by gcongr
      _ = C := by dsimp [C]; ring
  change ‖⟪x, L y⟫_ℂ - ⟪x, R y⟫_ℂ‖ ≤ _
  calc
    _ = ‖(⟪x, L y⟫_ℂ - ⟪P x, L y⟫_ℂ) + (⟪P x, L y⟫_ℂ - ⟪P x, L (P y)⟫_ℂ) +
          (⟪x, R (P y)⟫_ℂ - ⟪x, R y⟫_ℂ)‖ := by
      rw [sub_add_sub_cancel, hmid, sub_add_sub_cancel]
    _ ≤ C + C + C :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)
    _ = 3 * ‖M‖ * a * b * toll i := by dsimp [C]; ring
    _ ≤ _ := by
      gcongr
      norm_num

/-- A single matrix on the retained support controls all test vectors that
are close to their averages at the discarded bits. -/
theorem reduce (hst : s ⊆ t) (htu : t ⊆ u)
    (M : Matrix (UniqueCFT.Entropy.Pattern t) (UniqueCFT.Entropy.Pattern t) ℂ) :
    ∃ N : Matrix (UniqueCFT.Entropy.Pattern s) (UniqueCFT.Entropy.Pattern s) ℂ, ‖N‖ ≤ ‖M‖ ∧
      ∀ (x y : EuclideanSpace ℂ (UniqueCFT.Entropy.Pattern u)) {a b : ℝ},
        0 ≤ a → 0 ≤ b → ‖x‖ ≤ a → ‖y‖ ≤ b →
        (∀ i (hi : i ∈ t \ s), ‖average (htu (Finset.mem_sdiff.mp hi).1) x - x‖ ≤ toll i * a) →
        (∀ i (hi : i ∈ t \ s), ‖average (htu (Finset.mem_sdiff.mp hi).1) y - y‖ ≤ toll i * b) →
        ‖⟪x, Wave.onRegion htu M y⟫_ℂ - ⟪x, Wave.onRegion (hst.trans htu) N y⟫_ℂ‖ ≤
          4 * ‖M‖ * a * b * ∑ i ∈ t \ s, toll i := by
  revert hst htu M
  refine Finset.strongInductionOn t ?_
  intro t ih hst htu M
  by_cases he : t ⊆ s
  · have hts : t = s := Finset.Subset.antisymm he hst
    subst t
    refine ⟨M, le_rfl, ?_⟩
    intro x y a b ha hb hx hy hdx hdy
    simp
  obtain ⟨i, hi, his⟩ := Finset.not_subset.mp he
  have hi' : i ∈ t \ s := Finset.mem_sdiff.mpr ⟨hi, his⟩
  have hserase : s ⊆ t.erase i := by
    intro j hj
    exact Finset.mem_erase.mpr ⟨fun h => his (h ▸ hj), hst hj⟩
  have herase := (Finset.erase_subset i t).trans htu
  obtain ⟨M', hM', hstep⟩ := average_onRegion htu hi M
  obtain ⟨N, hN, hind⟩ := ih (t.erase i) (Finset.erase_ssubset hi) hserase herase M'
  refine ⟨N, hN.trans hM', ?_⟩
  intro x y a b ha hb hx hy hdx hdy
  have hsub : t.erase i \ s ⊆ t \ s := by
    intro j hj
    obtain ⟨hjt, hjs⟩ := Finset.mem_sdiff.mp hj
    exact Finset.mem_sdiff.mpr ⟨Finset.erase_subset _ _ hjt, hjs⟩
  have hrest := hind x y ha hb hx hy (fun j hj => hdx j (hsub hj)) (fun j hj => hdy j (hsub hj))
  have hrest' : 0 ≤ ∑ j ∈ t.erase i \ s, toll j := Finset.sum_nonneg fun _ _ => toll_nonneg _
  have hsum : (∑ j ∈ t \ s, toll j) = toll i + ∑ j ∈ t.erase i \ s, toll j := by
    rw [Finset.erase_sdiff_comm, Finset.add_sum_erase _ _ hi']
  have hlocal := one_error htu hi M M' hM' hstep x y hx hy (hdx i hi') (hdy i hi')
  calc
    _ ≤ ‖⟪x, Wave.onRegion htu M y⟫_ℂ - ⟪x, Wave.onRegion herase M' y⟫_ℂ‖ +
        ‖⟪x, Wave.onRegion herase M' y⟫_ℂ - ⟪x, Wave.onRegion (hst.trans htu) N y⟫_ℂ‖ := by
      simpa only [dist_eq_norm] using dist_triangle
        (⟪x, Wave.onRegion htu M y⟫_ℂ) (⟪x, Wave.onRegion herase M' y⟫_ℂ)
        (⟪x, Wave.onRegion (hst.trans htu) N y⟫_ℂ)
    _ ≤ (4 * ‖M‖ * a * b * toll i) + (4 * ‖M'‖ * a * b * ∑ j ∈ t.erase i \ s, toll j) :=
      add_le_add hlocal hrest
    _ ≤ (4 * ‖M‖ * a * b * toll i) + (4 * ‖M‖ * a * b * ∑ j ∈ t.erase i \ s, toll j) := by
      gcongr
    _ = _ := by rw [hsum]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge
end
