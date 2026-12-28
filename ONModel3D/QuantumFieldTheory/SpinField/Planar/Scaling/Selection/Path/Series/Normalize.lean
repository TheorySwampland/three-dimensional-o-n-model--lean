module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series.Step

/-! Normalize the periodic field in magnetic coordinates. All raw factors
are expressed in the common independent variable, but the moving frames
and the band may live in distinct spaces. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series

open Filter Meet
open scoped Topology

variable {ι E X F U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {l : Filter ι} {w : ι → ℝ}
    {f : Family ι E X} {g : Family ι E E}
    {P : Family ι E (U →L[ℝ] E)} {J : Family ι E (F →L[ℝ] E)}
    {Y W : Family ι E (E →L[ℝ] U)} {T : Family ι E (F →L[ℝ] U)}
    {R : Family ι E (X →L[ℝ] F)} {H H' : Family ι E (X →L[ℝ] E)}
    {K : Family ι E (X →L[ℝ] X)} {G D : Family ι E (E →L[ℝ] E)}
    {L : Family ι E (F →L[ℝ] F)}

/-- Reading the projected table equation gives the moving Jacobian. -/
theorem column (hy : Modulo l w f (Y ⋄ H) (T ⋄ R))
    (hp : IsIdentity l (P ⋄ Y)) (hj : Close l w (P ⋄ T) J)
    (hb : BoundedCoeff l P) (hr : BoundedCoeff l R) :
    Modulo l w f H (J ⋄ R) := by
  have h₁ : Close l w H (P ⋄ Y ⋄ H) := (hp.after H).symm.trans (chain_assoc _ _ _)
  have h₂ : Close l w (P ⋄ T ⋄ R) (J ⋄ R) :=
    (chain_assoc _ _ _).symm.trans (hj.left _ hr)
  exact (h₁.modulo f).trans ((hy.after hb).trans (h₂.modulo f))

theorem table (hy : Modulo l w f (Y ⋄ H) (T ⋄ R)) (hc : Modulo l w f H (J ⋄ R))
    (hW : Close l w (W ⋄ J) T) (hw : BoundedCoeff l W) (hr : BoundedCoeff l R) :
    Modulo l w f (Y ⋄ H) (W ⋄ H) := by
  have he : Close l w (T ⋄ R) (W ⋄ J ⋄ R) :=
    (hW.symm.left _ hr).trans (chain_assoc _ _ _)
  exact hy.trans ((he.modulo f).trans (hc.after hw).symm)

/-- The time step is translated before passing to the ideal. Only now
can its Jacobian at the shifted point be replaced by the unshifted one. -/
theorem drift (hg : Modulo l w f ((identity ι E E + G) ⋄ H) (H' ⋄ (identity ι E X + K)))
    (hs : Modulo l w f H' H) (hc : Modulo l w f H (J ⋄ R))
    (hl : Modulo l w f (R ⋄ (identity ι E X + K)) ((identity ι E F + L) ⋄ R))
    (hd : Close l w (D ⋄ J) (J ⋄ L)) (hK : BoundedCoeff l K) (hR : BoundedCoeff l R)
    (hJ : BoundedCoeff l J) (hD : BoundedCoeff l D) :
    Modulo l w f (G ⋄ H) (D ⋄ H) := by
  have h₁ := (hg.step hs hK).trans (hc.before hK)
  have h₂ := hl.symm.remove_identity.symm.after hJ
  have h₃ : Close l w (J ⋄ L ⋄ R) (D ⋄ J ⋄ R) :=
    (chain_assoc _ _ _).symm.trans ((hd.symm.left _ hR).trans (chain_assoc _ _ _))
  exact h₁.trans (((chain_assoc _ _ _).modulo f).trans
    (h₂.trans ((h₃.modulo f).trans (hc.after hD).symm)))

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ E]

/-- Cancel the change of coordinates and replace the letter ideal by
the magnetic ideal using the averaged Jacobian of the step. -/
theorem normalize {B : Family ι E (X →L[ℝ] E)}
    (he : Modulo l w f (Y ⋄ H) (W ⋄ H)) (hh : Nondegenerate l H)
    (hb : Modulo l w f H B) (hm : Factor l w g f B)
    (hdim : Module.finrank ℝ X = Module.finrank ℝ E) (hH : BoundedCoeff l H)
    (hn : ∀ᶠ t in l, 0 ≤ w t) (hw : Tendsto w l (𝓝 0))
    (hf : Tendsto (fun s => origin (f s)) l (𝓝 0)) :
    Multiple l w (Y-W) g := by
  have hi := hh.of_modulo hb hn hw hf
  exact (Modulo.iff_multiple hn).mp ((he.cancel_right hh hdim hH).replace
    (reverse_factor hm hi hdim hn))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series
