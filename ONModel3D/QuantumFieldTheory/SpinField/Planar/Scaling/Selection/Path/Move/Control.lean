module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Chain

/-! Derive the two magnetic control equations directly from the
letter response, monodromy and the projected calibration. The same
translated derivative is used before and after reduction modulo the
letter drift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move

open Filter Asymptotics Finset Meet Series
open scoped Topology

variable {ι κ X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι} {b : Filter κ}
    {a : ι → ℝ} {x : ι → X} {p q : Family ι X E}
    {F U : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {u : Family ι X X} {c : Family ι X F}
    {T : Family ι X (U →L[ℝ] E)} {R : Family ι X (X →L[ℝ] U)}
    {W : Family ι X (F →L[ℝ] E)} {D : Family ι X (F →L[ℝ] F)}
    {L : Family ι X (U →L[ℝ] U)}

open Secant

theorem remove_shift {φ : Family ι X F}
    (hs : Step l a φ u c) (hp : BoundedCoeff l φ)
    (hu : BoundedCoeff l u) (hc : BoundedCoeff l c)
    (h₀ : (fun i => origin (u i)) =O[l] a) (ha : PositiveScale l a) :
    Modulo l a u (derivative c) (derivative φ ⋄ derivative u) := by
  obtain ⟨_,H,_,_,hH,hg,hstep,_⟩ := hs.secant hp hu h₀ ha.zero ha.pos
  have hi := (shifted_chain hs hp hc hu h₀ ha hH hstep).modulo u
  have hk : BoundedCoeff l (identity ι X X + derivative u) :=
    bounded_add bounded_identity (bounded_deriv hu)
  have he : Close l a (derivative φ ⋄ (identity ι X X + derivative u))
      (derivative φ + derivative φ ⋄ derivative u) :=
    (add_right _ _ _).trans ((identity_ok.before _).add (Close.refl _))
  have hh := (hi.trans (hg.before hk)).trans (he.modulo u)
  simpa only [add_sub_cancel_left] using hh.sub (Modulo.refl u (derivative φ))

theorem control (P : E →L[ℝ] F)
    (hs : Step l a (column P p) u c) (hp : BoundedCoeff l p)
    (hu : BoundedCoeff l u) (hc : BoundedCoeff l c)
    (h₀ : (fun i => origin (u i)) =O[l] a) (ha : PositiveScale l a)
    (ht : Modulo l a u (derivative p) (T ⋄ R))
    (hl : Modulo l a u (R ⋄ (identity ι X X + derivative u)) ((identity ι X U + L) ⋄ R))
    (hw : Modulo l a u (W ⋄ fixed X P ⋄ T) T)
    (hd : Modulo l a u (D ⋄ fixed X P ⋄ T) ((fixed X P ⋄ T) ⋄ L))
    (hT : BoundedCoeff l T) (hR : BoundedCoeff l R)
    (hW : BoundedCoeff l W) (hD : BoundedCoeff l D) :
    Modulo l a u (derivative p) (W ⋄ derivative (column P p)) ∧
    Modulo l a u (derivative c) (D ⋄ derivative (column P p)) := by
  refine ⟨table P ht hw hW hR, ?_⟩
  let J := fixed X P ⋄ T
  have hJ : BoundedCoeff l J := chain_bounded (bounded_constant _) hT
  have hπ := project P ht
  have hdu : BoundedCoeff l (derivative u) := bounded_deriv hu
  have h₁ := (remove_shift hs (column_bound P hp) hu hc h₀ ha).trans (hπ.before hdu)
  have h₂ := hl.symm.remove_identity.symm.after hJ
  have h₃ : Modulo l a u (J ⋄ L ⋄ R) (D ⋄ J ⋄ R) :=
    ((chain_assoc _ _ _).symm.modulo u).trans
      ((hd.symm.before hR).trans ((chain_assoc _ _ _).modulo u))
  exact h₁.trans (((chain_assoc _ _ _).modulo u).trans
    (h₂.trans (h₃.trans (hπ.after hD).symm)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move
end
