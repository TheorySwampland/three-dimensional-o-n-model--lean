module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Raise.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Kill
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Control

/-! Translation invariance of the entire actual formal law. The
argument is in the original ring and hence works on every arc. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local

open Critical Reference Module MvPowerSeries
open Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Center (reading Same)
open Meet.Restart.Layer (shiftMap)
open LocalTest (regular)
open Raise
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    (s : Setup v r)

theorem translated_law (u : Site) : translated s u = s.dynamics.Q := by
  have hw : WellFounded (fun a b : Fin r →₀ ℕ => a.degree < b.degree) :=
    (measure fun a : Fin r →₀ ℕ => a.degree).wf
  have h (d : Fin r →₀ ℕ) : ∀ j, term d (translated s j) = term d s.dynamics.Q := by
    refine hw.induction (C := fun e => ∀ j,
      term e (translated s j) = term e s.dynamics.Q) d ?_
    intro e ih j
    have hs (w : Site) : Same e.degree (translated s w) s.dynamics.Q :=
      fun a ha => ih a ha w
    have hc := Letter.Period.Local.Control.coefficient s e
    obtain ⟨B,hB⟩ := kill_table v _ (Raise.controlled (v := v) hc j)
      (first_site s e j (hs j))
    have hk : Kills v j (term e s.dynamics.Q) := by
      refine ⟨B,fun n f x hx hf => ?_⟩
      have hz := hB n f x hx hf
      rwa [discrepancy_apply,sub_eq_zero] at hz
    apply LinearMap.ext
    exact restore hc (fun w => first_step s e w (hs w)) hk
  exact Series.ext fun d => h d u

theorem reading_translate (u : Site) (x : Series (Fin r) (regular v.fixed)) :
    reading s.dynamics.Q (linear (shiftMap v.fixed v.homogeneous u) x) =
      reading s.dynamics.Q x := by
  rw [← translated_read,translated_law]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local
end
