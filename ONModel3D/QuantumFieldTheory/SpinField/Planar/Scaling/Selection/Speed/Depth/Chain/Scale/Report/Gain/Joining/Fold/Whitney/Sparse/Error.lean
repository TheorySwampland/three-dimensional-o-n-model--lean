module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Sparse.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Sparse.Carry

/-! One local marginal controls the conditioning mass on both sides of the comparison. -/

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

theorem error_bound (hd : 1 ≤ d) (hδ : 0 < δ)
    (ho : ∑ x, q.fresh x = 1)
    (hr : ∑ x, q.fresh x * loss d (c x)^2 ≤ δ)
    (he : ∀ y, ∑ i, q.fresh (y,i) * c (y,i) = q.base y * b y)
    (he' : ∀ y, ∑ i, q'.fresh (y,i) * c' (y,i) = q'.base y * b' y)
    (hf : gap (mass q.fresh c) (mass q'.fresh c') ≤ δ) :
    let u := positive q c hδ
    Switch.error u.fresh q.fresh c ≤ 3*δ ∧ Switch.error u.base q.base b ≤ 3*δ ∧
    Switch.error u.fresh q'.fresh c' ≤ 3*δ ∧ Switch.error u.base q'.base b' ≤ 3*δ := by
  let u := positive q c hδ
  have h₀ := local_bound hd hδ ho hr
  have h₁ : gap u.fresh (mass q.fresh c) ≤ 3*δ := h₀.trans (by linarith)
  have h₂ : gap u.fresh (mass q'.fresh c') ≤ 3*δ :=
    (triangle u.fresh (mass q.fresh c) (mass q'.fresh c')).trans
      ((add_le_add h₀ hf).trans (by linarith))
  exact ⟨h₁,(bottom_bound he).trans h₁,h₂,(bottom_bound he').trans h₂⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer
end
