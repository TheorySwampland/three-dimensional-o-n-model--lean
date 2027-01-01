module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Word

/-! Each occurrence in a finite word keeps its original chart.
Restriction uses the original indices, including repeated centers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

structure Graph where
  word : Family
  pole : Fin word.1 → Atlas.Space
  unit : ∀ i, ‖pole i‖ = 1

namespace Graph

abbrev Poles (n : ℕ) := {z : Fin n → Atlas.Space // ∀ i, ‖z i‖ = 1}

abbrev Code := Σ n : ℕ, (Fin n → Item) × Poles n

def code : Graph ≃ Code where
  toFun g := ⟨g.word.1,g.word.2,⟨g.pole,g.unit⟩⟩
  invFun c := ⟨⟨c.1,c.2.1⟩,c.2.2.val,c.2.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : MeasurableSpace Graph := MeasurableSpace.comap code inferInstance

theorem measurable_code : Measurable code := Measurable.of_comap_le le_rfl

theorem measurable_decode : Measurable code.symm := by
  refine measurable_iff_comap_le.mpr ?_
  change MeasurableSpace.comap code.symm (MeasurableSpace.comap code _) ≤ _
  rw [MeasurableSpace.comap_comp,Equiv.self_comp_symm,MeasurableSpace.comap_id]

def assemble (n : ℕ) (x : (Fin n → Item) × Poles n) :=
  code.symm ⟨n,x⟩

theorem measurable_assemble (n : ℕ) : Measurable (assemble n) := by
  have h : Measurable (fun x : (Fin n → Item) × Poles n => (⟨n,x⟩ : Code)) :=
    fun _ he => MeasurableSpace.measurableSet_iInf.mp he n
  exact measurable_decode.comp h

theorem measurable {E : Type*} [MeasurableSpace E] {f : Graph → E}
    (h : ∀ n, Measurable (f ∘ assemble n)) : Measurable f := by
  have he : Measurable (f ∘ code.symm) :=
    fun _ hs => MeasurableSpace.measurableSet_iInf.mpr fun n => h n hs
  simpa only [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] using he.comp measurable_code

theorem measurable_word : Measurable word :=
  measurable fun n => (Network.Flow.measurable_mk n).comp measurable_fst

def select (g : Graph) {n : ℕ} (e : Fin n → Fin g.word.1) : Graph where
  word := ⟨n,g.word.2 ∘ e⟩
  pole := g.pole ∘ e
  unit i := g.unit (e i)

def single (z : Atlas.Space) (hz : ‖z‖ = 1) (w : Family) : Graph :=
  ⟨w,fun _ => z,fun _ => hz⟩

theorem measurable_single (z : Atlas.Space) (hz : ‖z‖ = 1) :
    Measurable (single z hz) := by
  refine measurable_family fun n => ?_
  have h : Measurable (fun x : Fin n → Item =>
      (x,(⟨fun _ => z,fun _ => hz⟩ : Poles n))) := measurable_id.prodMk measurable_const
  exact (measurable_assemble n).comp h

end Graph

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
