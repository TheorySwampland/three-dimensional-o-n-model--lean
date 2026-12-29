module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Far.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Far.Gap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Small mutual information screens a joint exterior reading by an annular contraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Far

open Matrix Light.Wave
open scoped Kronecker Matrix.Norms.L2Operator InnerProductSpace

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

open UniqueCFT.Entropy

/-- Replace a reading spread across the whole complement of the first region
by one acting on neither visible region. A single replacement works for all
operators supported on the first region. -/
theorem replacement (A : Matrix K (I × J) ℂ) (ρ : Matrix (I × J) (I × J) ℝ)
    (hA : Aᴴ*A = ρ.map Complex.ofReal) (hρ : ρ.PosSemidef) (hr : ρ.trace = 1)
    (ha : ‖embed Aᵀ‖ = 1) {δ : ℝ} (hδ : 0 ≤ δ) (hinfo : Mutual.info ρ ≤ (δ^2/4)^2/27)
    (Y : Space (I × J) K →L[ℂ] Space (I × J) K)
    (hy : ∀ X : Matrix I I ℂ, Commute Y (west J K X)) :
    ∃ Z : Space (I × J) K →L[ℂ] Space (I × J) K,
      ‖Z‖ ≤ ‖Y‖ ∧ (∀ X : Matrix I I ℂ, Commute Z (west J K X)) ∧
      (∀ X : Matrix J J ℂ, Commute Z (east I K X)) ∧
      ∀ X : Matrix I I ℂ, let v := embed Aᵀ
      ‖inner ℂ (west J K X v) (Z v) - inner ℂ (west J K X v) (Y v)‖ ≤
        (2*δ*‖Y‖)*‖west J K X‖ := by
  obtain ⟨W,hW,he⟩ := swap_gap A ρ hA hρ hr (by positivity) hinfo
  let v := embed Aᵀ
  let L := link v ha W
  have hL : ‖L‖ ≤ 1 := (link_le v ha W).trans hW
  have hw : Wired v W L := wired_link v ha W
  have hn : ‖L v - copy v ha v‖ ≤ δ := by
    apply (sq_le_sq₀ (norm_nonneg _) hδ).mp
    unfold L v
    rw [link_error]
    exact he.trans_eq (by ring)
  exact ⟨clip L (first Y),(clip_norm hL _).trans (first_le Y),
    fun X => hw.west_clip X (hy X),fun X => hw.east_clip X,fun X =>
      hw.coefficient ha hL hn X⟩

end Far

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
