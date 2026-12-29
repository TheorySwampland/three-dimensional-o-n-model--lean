module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Pose
import Mathlib.Tactic.FinCases

/-! The four finite windows determine the six sampled collar records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer

open Filter Set Metric UniqueCFT.Entropy
open Critical (Spacing)
open UniqueCFT.Entropy.Sweep (cell)
open Recovery.Plane.Contact (collarInner collarOuter collarRegion collarInner_window
  collarOuter_window planePosition)
open scoped Topology

/-- The outer windows, each ring, the combined rings and the full exterior. -/
def collarSites (A B P Q : ℕ → Finset Sweep.Site) (i : Fin 6) (n : ℕ) : Set Sweep.Site :=
  ![(↑(P n) : Set Sweep.Site),↑(Q n),↑(P n \ A n),↑(Q n \ B n),
    ↑((P n \ A n) ∪ (Q n \ B n)),(↑(A n ∪ B n) : Set Sweep.Site)ᶜ] i

/-- One position rule selects all six collar regions on the moving lattice. -/
theorem pose_collar {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) {ω : ℕ → Circle × ℂ}
    (hω : ∀ n, (ω n).2 ∈ cell) {a : Circle} (ha : Tendsto (fun n => (ω n).1) atTop (𝓝 a))
    {b : ℕ → Spacing} (hb : Tendsto (fun n => (b n).val * Real.exp (t n)) atTop (𝓝 1))
    (S T : Finset ℂ) (r q s : ℝ) :
    let sample (X : Set ℂ) := sites t ω (rotation a '' X)
    ∃ p : ℕ → Sweep.Site → ℂ, ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, ∀ x, dist (p n x) (planePosition (b n) x) ≤ e n) ∧
      ∀ᶠ n in atTop, ∀ i : Fin 6, p n ⁻¹' collarRegion S T r q i s =
        collarSites (sample (collarInner S r s)) (sample (collarInner T q s))
          (sample (collarOuter S r s)) (sample (collarOuter T q s)) i n := by
  let F := collarInner S r s
  let G := collarInner T q s
  let P := collarOuter S r s
  let Q := collarOuter T q s
  let sample (X : Set ℂ) := sites t ω (rotation a '' X)
  have hbounded : Bornology.IsBounded (F ∪ G ∪ (P ∪ Q)) :=
    ((collarInner_window S r s).bounded.union (collarInner_window T q s).bounded).union
      ((collarOuter_window S r s).bounded.union (collarOuter_window T q s).bounded)
  obtain ⟨R,hR⟩ := hbounded.exists_norm_le
  have hpos : 0 < max R 0 + 1 := add_pos_of_nonneg_of_pos (le_max_right _ _) zero_lt_one
  have hsubset : F ∪ G ∪ (P ∪ Q) ⊆ closedBall 0 (max R 0 + 1) := fun x hx =>
    mem_closedBall_zero_iff.mpr ((hR x hx).trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)))
  obtain ⟨p,e,he,hp,h⟩ := pose ht hω ha hb hpos
  refine ⟨p,e,he,hp,?_⟩
  filter_upwards [h] with n hn
  intro i
  have hF : p n ⁻¹' F = ↑(sample F n) := hn F (fun _ h => hsubset (Or.inl (Or.inl h)))
  have hG : p n ⁻¹' G = ↑(sample G n) := hn G (fun _ h => hsubset (Or.inl (Or.inr h)))
  have hP : p n ⁻¹' P = ↑(sample P n) := hn P (fun _ h => hsubset (Or.inr (Or.inl h)))
  have hQ : p n ⁻¹' Q = ↑(sample Q n) := hn Q (fun _ h => hsubset (Or.inr (Or.inr h)))
  fin_cases i
  · exact hP
  · exact hQ
  · change p n ⁻¹' (P \ F) = ↑(sample P n \ sample F n)
    simp only [preimage_sdiff,hP,hF,Finset.coe_sdiff]
  · change p n ⁻¹' (Q \ G) = ↑(sample Q n \ sample G n)
    simp only [preimage_sdiff,hQ,hG,Finset.coe_sdiff]
  · change p n ⁻¹' ((P \ F) ∪ (Q \ G)) = ↑((sample P n \ sample F n) ∪ (sample Q n \ sample G n))
    simp only [preimage_union,preimage_sdiff,hP,hF,hQ,hG,Finset.coe_union,Finset.coe_sdiff]
  · change p n ⁻¹' (F ∪ G)ᶜ = (↑(sample F n ∪ sample G n) : Set Sweep.Site)ᶜ
    simp only [preimage_compl,preimage_union,hF,hG,Finset.coe_union]

/-- Exact sampling provides the open and closed bounds for collar transport. -/
theorem collarSites_bracket {p : ℕ → Sweep.Site → ℂ} {A B P Q : ℕ → Finset Sweep.Site}
    {S T : Finset ℂ} {r q s : ℝ}
    (h : ∀ᶠ n in atTop, ∀ i : Fin 6, p n ⁻¹' collarRegion S T r q i s = collarSites A B P Q i n) :
    ∀ᶠ n in atTop, ∀ i : Fin 6,
      p n ⁻¹' collarRegion S T r q i s ⊆ collarSites A B P Q i n ∧
      collarSites A B P Q i n ⊆ p n ⁻¹' closure (collarRegion S T r q i s) :=
  h.mono fun n hn i => by
    rw [← hn i]
    exact ⟨Subset.rfl,preimage_mono subset_closure⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer
end
