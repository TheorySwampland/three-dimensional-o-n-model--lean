module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Calibration

/-! Separate the period contribution in the actual insertion before differentiating the correction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move

open Filter Asymptotics Meet Series Secant
open scoped Topology

variable {ι X V G U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {l : Filter ι} {w : ι → ℝ} {u : Family ι X X}
    {R : Family ι X (X →L[ℝ] G)} {p : Family ι X V}
    {M : Family ι X (G →L[ℝ] G)}

theorem Evaluates.add {a b : Family ι X U} {A B : V → U}
    (ha : Evaluates l w p A a) (hb : Evaluates l w p B b) :
    Evaluates l w p (fun v => A v + B v) (a+b) := by
  refine ⟨bounded_add ha.bounded hb.bounded,fun y hy => ?_⟩
  change Agree _ _ (values (a ∘ Prod.fst + b ∘ Prod.fst) (fun _ => y)) _
  rw [values_add]
  exact (ha.value y hy).add (hb.value y hy)

theorem correction_term (L : V →L[ℝ] U) {c : Family ι X (G →L[ℝ] V)}
    (hc : BoundedCoeff l c) (hu : BoundedCoeff l u)
    (hm : Modulo l w u (R ⋄ (identity ι X X + derivative u)) ((identity ι X G + M) ⋄ R)) :
    Modulo l w u ((fixed X L ⋄ c ⋄ R) ⋄ derivative u) (((fixed X L ⋄ c) ⋄ M) ⋄ R) := by
  have hl : BoundedCoeff l (fixed X L : Family ι X (V →L[ℝ] U)) := bounded_constant _
  have h₁ := ((chain_assoc (w := w) (fixed X L) c R).symm.modulo u).before (bounded_deriv hu)
  have h₂ := hm.symm.remove_identity.symm.after (chain_bounded hl hc)
  exact h₁.trans (((chain_assoc _ _ _).modulo u).trans
    (h₂.trans ((chain_assoc _ _ _).symm.modulo u)))

variable [CompleteSpace V] [CompleteSpace U] [CompleteSpace G]
    {A D : V → G →L[ℝ] U} {C : V → G →L[ℝ] V} {B : V → G →L[ℝ] G}
    {a d : FormalMultilinearSeries ℝ V (G →L[ℝ] U)}
    {c : FormalMultilinearSeries ℝ V (G →L[ℝ] V)}
    {m : FormalMultilinearSeries ℝ V (G →L[ℝ] G)} {o : V}

/-- The uncorrected insertion uses the full period field. The phase identity
and period equation move its extra term to the derivative of the letter step. -/
theorem drive (L : V →L[ℝ] U) (hA : HasFPowerSeriesAt A a o)
    (hD : HasFPowerSeriesAt D d o) (hC : HasFPowerSeriesAt C c o)
    (hB : HasFPowerSeriesAt B m o)
    (he : ∀ᶠ v in 𝓝 o, D v + (L.comp (C v)).comp (B v) = A v)
    (hp : BoundedCoeff l p) (ho : Tendsto (fun n => origin (p n)) l (𝓝 o))
    (hw : PositiveScale l w) (hu : BoundedCoeff l u) (hR : BoundedCoeff l R)
    (hm : Modulo l w u (R ⋄ (identity ι X X + derivative u))
      ((identity ι X G + atTable m o p) ⋄ R))
    (hr : Modulo l w u (derivative (read L p)) (atTable d o p ⋄ R)) :
    Modulo l w u (derivative (read L p) + (fixed X L ⋄ atTable c o p ⋄ R) ⋄ derivative u)
      (atTable a o p ⋄ R) := by
  have h₁ := Evaluates.field hD hp ho hw.zero
  have h₂ := Evaluates.field hC hp ho hw.zero
  have h₃ := Evaluates.field hB hp ho hw.zero
  have h₄ := ((Evaluates.constant L).compose h₂ hw.zero).compose h₃ hw.zero
  have h₅ := (h₁.add h₄).close (Evaluates.field hA hp ho hw.zero) hp ho hw he
  have hh := correction_term L h₂.bounded hu hm
  exact (hr.add hh).trans (((add_left _ _ _).symm.modulo u).trans
    ((h₅.modulo u).before hR))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move
end
