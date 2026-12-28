module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Calibration

/-! Transfer the full one-step insertion and extract its normalized period matrix in the moving ideal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move

open Filter Asymptotics Finset Meet Series Secant
open scoped Topology

variable {ι X G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {l : Filter ι} {w : ι → ℝ} {u : Family ι X X}
    {R R' K : Family ι X (X →L[ℝ] G)} {L M : Family ι X (G →L[ℝ] G)}

theorem periodic [CompleteSpace G]
    (h : Translates l w (fun i => origin (u i)) R R')
    (hR : BoundedCoeff l R) (hR' : BoundedCoeff l R') (hu : BoundedCoeff l u)
    (h₀ : (fun n => origin (u n)) =O[l] w) (hw : PositiveScale l w)
    (he : Close l w K (transfer R' u ⋄ (identity ι X X + derivative u))) :
    Modulo l w u (R ⋄ (identity ι X X + derivative u)) K :=
  ((h.transfer_modulo hR hR' hu h₀ hw).symm.before
    (bounded_add bounded_identity (bounded_deriv hu))).trans (he.symm.modulo u)

theorem period_replace
    (hr : Modulo l w u (R ⋄ (identity ι X X + derivative u)) ((identity ι X G + L) ⋄ R))
    (hR : BoundedCoeff l R) (he : Modulo l w u L M) :
    Modulo l w u (R ⋄ (identity ι X X + derivative u)) ((identity ι X G + M) ⋄ R) :=
  hr.trans (((Modulo.refl u (identity ι X G)).add he).before hR)

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ G]

/-- An actual period matrix is obtained by cancelling the physical response.
Its defining equation holds up to arbitrary powers before passing to the ideal. -/
theorem period_matrix (hR : BoundedCoeff l R) (hK : BoundedCoeff l K)
    (hi : Nondegenerate l R) (hdim : Module.finrank ℝ X = Module.finrank ℝ G)
    (he : Modulo l w u (R ⋄ (identity ι X X + derivative u)) K) :
    ∃ L : Family ι X (G →L[ℝ] G), BoundedCoeff l L ∧
      Close l w ((identity ι X G + L) ⋄ R) K ∧
      Modulo l w u (R ⋄ (identity ι X X + derivative u)) ((identity ι X G + L) ⋄ R) := by
  obtain ⟨B,hB,hid⟩ := hi.left hdim hR
  let L := K ⋄ B - identity ι X G
  have hh : Close l w ((identity ι X G + L) ⋄ R) K := by
    rw [show identity ι X G + L = K ⋄ B by unfold L; rw [add_sub_cancel]]
    exact (chain_assoc _ _ _).trans (hid.before _)
  exact ⟨L,bounded_sub (chain_bounded hK hB) bounded_identity,hh,he.trans (hh.symm.modulo u)⟩

theorem period_unique (hR : BoundedCoeff l R) (hi : Nondegenerate l R)
    (hdim : Module.finrank ℝ X = Module.finrank ℝ G)
    (hL : Modulo l w u (R ⋄ (identity ι X X + derivative u)) ((identity ι X G + L) ⋄ R))
    (hM : Modulo l w u (R ⋄ (identity ι X X + derivative u)) ((identity ι X G + M) ⋄ R)) :
    Modulo l w u L M :=
  (hL.symm.remove_identity.trans hM.symm.remove_identity.symm).cancel_right hi hdim hR

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move
end
