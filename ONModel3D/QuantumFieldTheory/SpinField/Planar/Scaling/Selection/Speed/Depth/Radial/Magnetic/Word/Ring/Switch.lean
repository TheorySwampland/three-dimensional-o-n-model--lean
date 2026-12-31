module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield.Switch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Variation
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Limit.Finite

/-! Turn the variation estimate of a physical report into the two-copy
exchange bound used by the signed tower. No positive lower bound on a
record atom is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring

open MeasureTheory ProbabilityTheory Finset
open Recovery.Layer.Band (observed separate)
open Stress.Fixed.Gap.Report (error)
open Chain.Scale.Report.Gain.Carrier (variation separate_atom)
open WordJet.Shield (mass mix Switch Preserved)
open scoped Classical ProbabilityTheory

variable {Ω A B C : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSingletonClass C] [StandardBorelSpace A] [StandardBorelSpace B]
    [Nonempty A] [Nonempty B] {x : Ω → A} {z : Ω → B} {R : Ω → C}

def swap (p q : C × A × B) : C × A × B := (p.1,q.2.1,p.2.2)

variable [Fintype A] [Fintype B] [Fintype C]

omit [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSingletonClass C]
    [StandardBorelSpace A] [StandardBorelSpace B] [Nonempty A] [Nonempty B] in
theorem exchange : Switch (univ : Finset (C × A × B)) Prod.fst swap :=
  ⟨fun _ _ _ _ => mem_univ _,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩

private theorem base (μ : Measure Ω) [IsProbabilityMeasure μ] (hx : Measurable x)
    (hz : Measurable z) (hR : Measurable R) (p : C × A × B) :
    mass univ (fun w => (observed μ x z R).real {w}) Prod.fst p =
      mass univ (fun w => (separate μ x z R).real {w}) Prod.fst p := by
  have he : (↑(univ.filter fun w : C × A × B => w.1 = p.1) : Set (C × A × B)) =
      {p.1} ×ˢ Set.univ := by ext; simp
  have : IsProbabilityMeasure (μ.map R) :=
    (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).mpr inferInstance
  have : IsFiniteMeasure (observed μ x z R) := by unfold observed; infer_instance
  have : IsFiniteMeasure (separate μ x z R) := by unfold separate; infer_instance
  rw [mass,mass,sum_measureReal_singleton,sum_measureReal_singleton,he,observed,separate,
    Recovery.Layer.Band.mass _ _ _ MeasurableSet.univ,probReal_univ,one_mul,
    map_measureReal_apply (hR.prodMk (hx.prodMk hz)) (by measurability),
    map_measureReal_apply hR (measurableSet_singleton _)]
  congr 1
  ext
  simp

theorem exchange_bound (μ : Measure Ω) [IsProbabilityMeasure μ] (hx : Measurable x)
    (hz : Measurable z) (hR : Measurable R) {δ : ℝ} (he : Stress.Fixed.Gap.Report.error μ x z R ≤ δ) :
    mix univ (fun w => (observed μ x z R).real {w}) Prod.fst swap (4*(2*δ)) := by
  have hp : Preserved univ Prod.fst swap (fun w => (separate μ x z R).real {w}) := by
    rintro ⟨i,u,v⟩ _ ⟨j,a,b⟩ _ h
    change i = j at h
    subst j
    simp only [swap,separate_atom μ hx hz hR,div_eq_mul_inv]
    ac_rfl
  exact exchange.mix hp (fun _ _ => measureReal_nonneg) (fun _ _ => measureReal_nonneg)
    (fun p _ => base μ hx hz hR p)
    ((Chain.Scale.Report.Gain.Carrier.variation μ hx hz hR).trans (mul_le_mul_of_nonneg_left he zero_le_two))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring
end
