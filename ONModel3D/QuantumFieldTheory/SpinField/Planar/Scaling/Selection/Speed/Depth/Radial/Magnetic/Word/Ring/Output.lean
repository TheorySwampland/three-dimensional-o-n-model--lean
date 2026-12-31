module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Adjoint

/-! Push the full initial history through the true channel.
An auxiliary draw may be retained in the middle observation
without changing the average over the output. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring

open Recovery.Layer.Band.Tree (combine extract extra glue extract_glue extra_glue glue_extract
  outer group)
open Recovery.Letter (Word)
open Meet.Separation (Outside transition)
open UniqueCFT.Report (Law)
open Critical Finset
open scoped Classical

variable {A H : Type} [Fintype A] [Fintype H] {p n N : ℕ}

open Recovery.Layer.Band (observed)
open Recovery.Layer.Band.Tree (word pair root word_measurable)
open Meet.Separation (origin history remote measurable_history measurable_remote)
open MeasureTheory ProbabilityTheory
variable [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace H] [MeasurableSingletonClass H]
    {r k : ℕ} (K : Site → Word H r → Law A) (q : Measure (Site → H))

open Reference (Letters entries)

variable [IsProbabilityMeasure q]

theorem output (z : Letters A) (hz : (pair K q).map Prod.snd = z.toMeasure)
    (F : Word A n → ℝ) :
    ∑ y, entries z (box n) y * F y =
      ∑ w, origin q w * ∑ y, (transition K w).mass y * F y := by
  let R := (box n).restrict (π := fun _ : Site => A)
  have hr : Measurable R := Finset.measurable_restrict _
  have h₀ (y) : entries z (box n) y = (z.toMeasure.map R).real {y} := by
    rw [map_measureReal_apply hr (measurableSet_singleton _)]
    rfl
  simp only [h₀]
  rw [mapped z.toMeasure hr,← hz,integral_map measurable_snd.aemeasurable
    (show Measurable (fun x => F (R x)) from (measurable_of_finite F).comp hr).aestronglyMeasurable]
  exact history_sum K q (le_refl n) (fun _ y => F y)

def hide (b : Law A) (p : ℕ) (K : Site → Word H r → Law A) (i : Site) :=
  if i ∈ box p then (fun _ => b) else K i

omit [Fintype H] [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace H]
    [MeasurableSingletonClass H] in
theorem inner_sum (b : Law A) (hp : p ≤ n) (w : Word (Word H r) n)
    (F : Word A n → ℝ) :
    ∑ y, (transition (hide b p K) w).mass y *
      ∑ u, (transition K (extract hp w)).mass u * F (glue p n u (extra p y)) =
      ∑ y, (transition K w).mass y * F y := by
  have he : outside (hide b p K) (extra p w) = outside K (extra p w) := by
    unfold outside
    apply congrArg Law.array
    funext i
    simp [hide,(mem_sdiff.mp i.property).2]
  rw [split_transition K hp,split_transition (hide b p K) hp,he]
  simp only [extra_glue,← sum_mul,(transition (hide b p K) _).total,one_mul]
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring
end
