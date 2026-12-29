module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Label.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Code.Measured

/-! Read out and reconstruct the label state using the original
distribution and the two one-sided errors, including null records. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Label

open Matrix Channel

variable {X Y I J U V Z : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V] [Fintype Z]
    [Fintype I] [Fintype J] [DecidableEq U] [DecidableEq V] [DecidableEq I] [DecidableEq J]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y] [Nonempty I] [Nonempty J]
    [Nonempty U] [Nonempty V]

theorem code (a : X × U → I) (b : Y × V → J) {P : Matrix ((X × U) × (Y × V)) Z ℝ}
    {δ : ℝ} (hp : ∀ x z, 0 ≤ P x z) (ht : ∑ z, ∑ x, P x z = 1)
    (he : leftError a P + rightError b P ≤ δ) :
    let ρ := P.map Real.sqrt * (P.map Real.sqrt)ᵀ
    let τ := Redraw.block (labelGram (labels a b P))
    ∃ (ea : Channel (X × U) (I × U)) (eb : Channel (Y × V) (J × V))
      (da : Channel (I × U) (X × U)) (db : Channel (J × V) (Y × V)),
      Close (2 * Real.sqrt δ) τ ((ea.tensor eb).map ρ) ∧
      Close (2 * Real.sqrt δ) (((readRecord X U).tensor (readRecord Y V)).map ρ)
        ((da.tensor db).map τ) :=
  code_density a b (cond a (left P)) (cond b (right P)) (labels a b P)
    (cond_nonneg a (left_nonneg hp)) (cond_nonneg b (right_nonneg hp))
    (cond_support _ _) (cond_support _ _) (cond_column _ _) (cond_column _ _)
    (supported a b hp) (table_nonneg _ _ hp) hp ht (normalized a b hp ht)
    ((error_le a b hp).trans he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Label
end
