module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Canonical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Inspect

/-! Use one common compatible input for records outside the support
of the current posterior. Reading the known prefix as part of the
token makes this correction a function of that token alone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open scoped Classical ENNReal ProbabilityTheory

variable {W : Type} [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    {Λ : Finset Site} {D F : Evidence W} {w v : Weight Λ W}
    {x y : Pattern 2 Λ × W}

open Sweep (State)
variable {T : Type} [Fintype T] {P : Panel T W} {s : State T} {i : T}
    {V : T → Probe Λ W} {u : Reading (Draw Λ W)}

structure Fill (D H A : Evidence W) (x : Draw Λ W) where
  paste : Draw Λ W → Draw Λ W
  measurable : Measurable paste
  prior : ∀ z, H.same x z → D.same x (paste z)
  next : ∀ z, H.same x z → A.same z (paste z)

namespace Fill

variable {H A : Evidence W} {z : Draw Λ W}
    (q : Fill D H A x) (hz : H.same x z)

def chosen (H : Evidence W) (z y : Draw Λ W) := if H.same z y then y else z

omit [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W] in
theorem accepts (hz : H.same x z) (y : Draw Λ W) : H.same x (chosen H z y) := by
  unfold chosen
  split
  · exact hz.trans ‹_›
  exact hz

omit [Fintype W] [MeasurableSingletonClass W] in
theorem writes (q : Fill D H A x) (hz : H.same x z) (y : Draw Λ W) :
    A.same (chosen H z y) (q.paste (chosen H z y)) :=
  q.next _ (accepts hz y)

omit [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W] in
theorem constant {y t : Draw Λ W} (h : (H.join A).same y t) :
    A.same (chosen H z y) (chosen H z t) := by
  obtain ⟨hh,ha⟩ := Evidence.same_join.mp h
  have he : H.same z y ↔ H.same z t :=
    ⟨fun g => g.trans hh,fun g => g.trans hh.symm⟩
  by_cases hy : H.same z y
  · simpa only [chosen,ite_eq_left hy,ite_eq_left (he.mp hy)] using ha
  simp only [chosen,ite_eq_right hy,ite_eq_right (mt he.mpr hy)]
  exact A.self _

def write (q : Fill (P.stage D s) H (P.one i) x) (hz : H.same x z)
    (hu : u = (H.join (P.one i)).reading)
    (hc : ∀ y, (P.stage D s).same x y → H.same x y) :
    Write P D s x i u where
  put y := q.paste (chosen H z y)
  measurable := q.measurable.comp
    (Measurable.ite (H.measurable_fiber z) measurable_id measurable_const)
  old y := q.prior _ (accepts hz y)
  correct y hy := by
    have h := writes q hz y
    rw [chosen,ite_eq_left (hz.symm.trans (hc _ hy))] at h
    simpa only [chosen,ite_eq_left (hz.symm.trans (hc _ hy))] using h
  constant y t he := by
    rw [hu,Evidence.view_eq] at he
    exact (writes q hz y).symm.trans ((constant he).trans (writes q hz t))

end Fill

theorem ready (hc : (V i).known.same x y)
    (hl : Local (V i) w (P.stage D s) x) (hr : Local (V i) w (P.stage F s) y)
    (h₁ : Fill (P.stage D s) (V i).known (P.one i) x)
    (h₂ : Fill (P.stage F s) (V i).known (P.one i) y)
    (hu : (V i).read = ((V i).known.join (P.one i)).reading) :
    Nonempty (Ready P D F s x y i V w) :=
  ⟨hc,hl,hr,h₁.write ((V i).known.self _) hu hl.known,h₂.write hc.symm hu hr.known,
    fun z => (h₁.writes ((V i).known.self _) z).symm.trans (h₂.writes hc.symm z)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw
end
