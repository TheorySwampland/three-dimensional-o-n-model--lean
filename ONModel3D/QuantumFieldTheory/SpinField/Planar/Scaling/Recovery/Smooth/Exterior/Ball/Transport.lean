module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Ball.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Ball.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Ball.Separated

/-!
# Transport both local readings in a single law

The sum of the two index sets labels the joint record. A measurable
function of either original record becomes a measurable function
on the corresponding transformed region.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior.Ball

open Critical MeasureTheory QFTInfra.Foundation

variable {μ : FieldLaw 2} {U V A B : Set (Point 2)} {C : ℝ}

def source (U V : Set (Point 2)) : Compact U ⊕ Compact V → SpinTest 2 :=
  Sum.elim Subtype.val Subtype.val

theorem Separated.transport (h : Separated μ A B C)
    (f : Compact U ⊕ Compact V → SpinTest 2)
    (hu : ∀ i x, x ∉ A → f (.inl i) x = 0)
    (hv : ∀ i x, x ∉ B → f (.inr i) x = 0)
    (he : μ.toMeasure.map (values (source U V)) = μ.toMeasure.map (values f)) :
    Separated μ U V C := by
  intro X Y hX hY hx hy
  obtain ⟨p,hp,rfl⟩ := factor hX
  obtain ⟨q,hq,rfl⟩ := factor hY
  let P (w : Compact U ⊕ Compact V → ℝ) := p (fun i => w (.inl i))
  let Q (w : Compact U ⊕ Compact V → ℝ) := q (fun i => w (.inr i))
  have hP : Measurable P := hp.comp (Measurable.of_eval fun _ => measurable_pi_apply _)
  have hQ : Measurable Q := hq.comp (Measurable.of_eval fun _ => measurable_pi_apply _)
  have hm := measurable_values (source U V)
  have hn := measurable_values f
  have ha : Measurable[information A] (P ∘ values f) := by
    let _ : MeasurableSpace (Field 2) := information A
    exact hp.comp (Measurable.of_eval fun i => evaluate (hu i))
  have hb : Measurable[information B] (Q ∘ values f) := by
    let _ : MeasurableSpace (Field 2) := information B
    exact hq.comp (Measurable.of_eval fun i => evaluate (hv i))
  have hi : MemLp (P ∘ values f) 2 μ.toMeasure := by
    rw [← memLp_map_measure_iff hP.aestronglyMeasurable hn.aemeasurable,← he,
      memLp_map_measure_iff hP.aestronglyMeasurable hm.aemeasurable]
    exact hx
  have hj : MemLp (Q ∘ values f) 2 μ.toMeasure := by
    rw [← memLp_map_measure_iff hQ.aestronglyMeasurable hn.aemeasurable,← he,
      memLp_map_measure_iff hQ.aestronglyMeasurable hm.aemeasurable]
    exact hy
  have hc := (Cross.map_iff hn hP hQ).mpr (h _ _ ha hb hi hj)
  rw [← he] at hc
  exact (Cross.map_iff hm hP hQ).mp hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior.Ball
end
