module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Test.Share

/-! Select one of finitely many patch tests from a remote
record. The same choice is made after redrawing the patch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open scoped Classical Topology

variable {L B K : Set Site} {U : Reading}
  {T : Type} [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T]
  {g : Patch.Spin → T} {F : T → Reading}

def select (g : Patch.Spin → T) (F : T → Reading) (σ : Patch.Spin) := F (g σ) σ

theorem select_valid (hg : Measurable g) (hf : ∀ i, Valid (F i)) :
    Valid (select g F) := by
  have hm : Measurable (fun q : T × Patch.Spin => F q.1 q.2) :=
    measurable_from_prod_countable_right fun i => (hf i).1
  exact ⟨hm.comp (hg.prodMk measurable_id),fun σ => (hf _).2 σ⟩

omit [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T] in
theorem share_select (L K : Set Site) (U : Reading) (F : T → Reading)
    (hg : DependsOn g B) (σ : Patch.Spin) :
    share L B K U (select g F) σ = share L B K U (F (g σ)) σ := by
  refine congrArg (· / supply L B K U σ) (integral_congr_ae (.of_forall fun τ => ?_))
  have he : g (paste B (σ,τ)) = g σ := hg fun _ h => StatisticalMechanics.keep_mem _ _ h
  simp only [select,he]

theorem report_select (hk : L ∩ B = K) (hu : Valid U)
    (hg : Measurable g) (hd : DependsOn g B) (hf : ∀ i, Valid (F i)) :
    (∫ σ, report L B K U (select g F) σ ∂vacuum) =
      ∫ σ, U σ * share L B K U (F (g σ)) σ ∂vacuum := by
  rw [report_share hk hu (select_valid hg hf)]
  simp_rw [share_select L K U F hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward
end
