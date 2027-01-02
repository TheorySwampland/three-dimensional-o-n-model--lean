module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Sparse.Intermediate

/-! Replace the two signed densities with the same honest conditional kernel. Its exact unit mass avoids amplification through long histories. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer

open Finset WordJet
open Magnetic.Word.Switch (Record error loss Bound)
open scoped Classical

variable {Y I J Ω : Type} [Fintype Y] [Fintype I] [Fintype J] [Fintype Ω]
    {δ T K : ℝ} {d : ℕ}
open Magnetic.Word.Switch (replacement pushed)
variable {p q q' : Record Y I J} {f f' : Y × I × J → ℝ}
    {b b' : Y → ℝ} {c c' : Y × I → ℝ} {a a' : Y × J → ℝ}

set_option maxHeartbeats 700000 in
theorem exchange (hd : 1 ≤ d) (ht : 1 ≤ T) (hK : 0 ≤ K) (hδ : 0 < δ)
    (hq : Shield.mix univ q.full Prod.fst Ring.swap δ)
    (hq' : Shield.mix univ q'.full Prod.fst Ring.swap δ)
    (h : Switch.Bound q f b c a d K δ) (h' : Switch.Bound q' f' b' c' a' d K δ)
    (ho : ∑ x, q.fresh x = 1)
    (hr : ∑ x, q.fresh x * loss d (c x)^2 ≤ δ)
    (he : ∀ y, ∑ i, q.fresh (y,i) * c (y,i) = q.base y * b y)
    (he' : ∀ y, ∑ i, q'.fresh (y,i) * c' (y,i) = q'.base y * b' y)
    (hf : gap (mass q.fresh c) (mass q'.fresh c') ≤ δ) :
    gap (mass q.full f) (mass q'.full f') ≤
      gap (mass q.past a) (mass q'.past a') + 6*(24*(T*δ+T⁻¹*K)) := by
  let u := positive q c hδ
  obtain ⟨h₀,h₁,h₂,h₃⟩ := error_bound hd hδ ho hr he he' hf
  have hl := intermediate ht hK hδ hq h h₀ h₁
  have hg := intermediate ht hK hδ hq' h' h₂ h₃
  refine (triangle _ (joined u q a) _).trans ?_
  refine (add_le_add hl (triangle _ (joined u q' a') _)).trans ?_
  rw [carry, symmetric (joined u q' a')]
  linarith only [hg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer
end
