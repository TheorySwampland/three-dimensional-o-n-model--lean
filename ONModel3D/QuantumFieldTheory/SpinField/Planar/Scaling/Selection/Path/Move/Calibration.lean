module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Restriction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Substitution

/-! Pointwise calibration suffices for the two differential controls
in letter coordinates. The hypotheses refer to the uncorrected table,
its response and one-period matrix. The correction and the change to
the measured column are performed here. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move

open Filter Asymptotics Finset Meet Series
open scoped Topology

variable {ι X V E F G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {l : Filter ι} {a : ι → ℝ} {o : V} {p q : Family ι X V}
    {T : V → G →L[ℝ] E} {M : V → G →L[ℝ] G}
    {W : V → F →L[ℝ] E} {D : V → F →L[ℝ] F}

open Secant

theorem calibration (P : E →L[ℝ] F)
    {T' : Family ι X (G →L[ℝ] E)} {M' : Family ι X (G →L[ℝ] G)}
    {W' : Family ι X (F →L[ℝ] E)} {D' : Family ι X (F →L[ℝ] F)}
    (hT : Evaluates l a p T T') (hM : Evaluates l a p M M')
    (hW : Evaluates l a p W W') (hD : Evaluates l a p D D')
    (hp : BoundedCoeff l p) (hc : Tendsto (fun i => origin (p i)) l (𝓝 o))
    (ha : PositiveScale l a)
    (he : ∀ᶠ v in 𝓝 o, (W v).comp (P.comp (T v)) = T v ∧
      (D v).comp (P.comp (T v)) = (P.comp (T v)).comp (M v)) :
    Close l a (W' ⋄ fixed X P ⋄ T') T' ∧
    Close l a (D' ⋄ fixed X P ⋄ T') ((fixed X P ⋄ T') ⋄ M') := by
  have hJ := (Evaluates.constant P).compose hT ha.zero
  exact ⟨(hW.compose hJ ha.zero).close hT hp hc ha (he.mono fun _ hi => hi.1),
    (hD.compose hJ ha.zero).close (hJ.compose hM ha.zero) hp hc ha
      (he.mono fun _ hi => hi.2)⟩

def atTable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (t : FormalMultilinearSeries ℝ V U) (o : V) (p : Family ι X V) : Family ι X U :=
  fun i => substitute t o (p i)

variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]
    {t : FormalMultilinearSeries ℝ V (G →L[ℝ] E)}
    {m : FormalMultilinearSeries ℝ V (G →L[ℝ] G)}
    {b : FormalMultilinearSeries ℝ V (F →L[ℝ] E)}
    {d : FormalMultilinearSeries ℝ V (F →L[ℝ] F)}
    {R : Family ι X (X →L[ℝ] G)} {u : Family ι X X}
    {A : Family ι X (X →L[ℝ] V)} {f : Family ι X F}

theorem raw_control (P : E →L[ℝ] F) (L : V →L[ℝ] E)
    (hT : HasFPowerSeriesAt T t o) (hM : HasFPowerSeriesAt M m o)
    (hW : HasFPowerSeriesAt W b o) (hD : HasFPowerSeriesAt D d o)
    (he : ∀ᶠ v in 𝓝 o, (W v).comp (P.comp (T v)) = T v ∧
      (D v).comp (P.comp (T v)) = (P.comp (T v)).comp (M v))
    (hp : BoundedCoeff l p) (hq : BoundedCoeff l q) (hu : BoundedCoeff l u)
    (hR : BoundedCoeff l R) (hf : BoundedCoeff l f)
    (ho : Tendsto (fun i => origin (q i)) l (𝓝 o))
    (ha : PositiveScale l a) (h₀ : (fun i => origin (u i)) =O[l] a)
    (hA : Factor l a (p-q) u A) (hstep : Step l a (column (P.comp L) p) u f)
    (hr : Modulo l a u (derivative (read L q) + (fixed X L ⋄ A) ⋄ derivative u)
      (atTable t o q ⋄ R))
    (hm : Modulo l a u (R ⋄ (identity ι X X + derivative u))
      ((identity ι X G + atTable m o q) ⋄ R)) :
    Modulo l a u (derivative (read L p)) (atTable b o p ⋄ derivative (column (P.comp L) p)) ∧
    Modulo l a u (derivative f) (atTable d o p ⋄ derivative (column (P.comp L) p)) := by
  have hn := ha.pos.mono fun _ hi => hi.le
  have hc : Modulo l a u p q := ⟨A,(factor_iff_close hn).mp hA⟩
  have hp₀ : Tendsto (fun i => origin (p i)) l (𝓝 o) := by
    simpa only [sub_add_cancel,zero_add] using!
      (hc.origin_limit hn ha.zero (h₀.trans_tendsto ha.zero)).add ho
  have ht := Evaluates.field hT hp hp₀ ha.zero
  have hw := Evaluates.field hW hp hp₀ ha.zero
  have hd := Evaluates.field hD hp hp₀ ha.zero
  have hl := Evaluates.field hM hp hp₀ ha.zero
  obtain ⟨hw',hd'⟩ := calibration P ht hl hw hd hp hp₀ ha he
  have h₁ := corrected_response L hp hq hu ha hA hr
  have h₂ := (substitute_modulo hT hp hq ho ha h₀ hc).symm.before hR
  have h₃ := ((Modulo.refl u (identity ι X G)).add
    (substitute_modulo hM hp hq ho ha h₀ hc).symm).before hR
  exact control P hstep (bounded_linear L hp) hu hf h₀ ha
    (h₁.trans h₂) (hm.trans h₃) (hw'.modulo u) (hd'.modulo u)
    ht.bounded hR hw.bounded hd.bounded

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move
end
