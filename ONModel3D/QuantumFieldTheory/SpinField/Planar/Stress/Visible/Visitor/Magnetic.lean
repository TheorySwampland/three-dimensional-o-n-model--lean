module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Transfer.Spin

/-! # The exterior magnetic word as a packet at fixed radius -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor

open Critical
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open QFTInfra.CFT hiding special
open Insertion.Radial Filter MeasureTheory
open scoped Topology ContDiff

open NonGaussian Scaling Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.Field.CorrelationFunction
open Sphere (PlaneWord)
open scoped Classical

open Construction.ContactGrid (spinWord)

variable {z : Spacing → Spacing} {δ : ℝ}

def probe (z : Spacing → Spacing) (k : ℕ) {m : ℕ} (l : Fin m → Fin 2)
    (y : Config 2 m) : Observable :=
  spinWord z (mesh k) l (meshSite (k-1) ∘ y)

theorem magnetic_packet (hz : SpinPrediction z) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ} (l : Fin m → Fin 2) (y : Config 2 m)
      {n : ℕ → ℕ}, Tendsto n atTop atTop →
      ∃ P : Packet n y (fun _ => δ) (fun _ => C), ∀ j, P.value j = probe z (n j) l y := by
  obtain ⟨C,hC,hc⟩ := hz mesh (fun k => ⌊δ*k⌋₊) δ mesh_vanishing hδ
    (PointSource.fraction_limit tendsto_id hδ)
  refine ⟨C,hC,?_⟩
  intro m l y n hn
  let P : Packet n y (fun _ => δ) (fun _ => C) := {
    x := fun j => meshSite (n j - 1) ∘ y
    q := fun j _ => ⌊δ*n j⌋₊
    X := fun j => Transfer.magnetic z (mesh (n j)) l
    place := ((tendsto_meshConfig y).comp (tendsto_sub_atTop_nat 1)).comp hn
    rad := fun _ => PointSource.fraction_limit hn hδ
    bounded := Eventually.of_forall fun j i =>
      (coordinate_bounded 0 (l i)).smul (z (mesh (n j))).val
    support := by
      refine Eventually.of_forall fun j i σ τ h => ?_
      simp only [Transfer.magnetic, h 0 (mem_box_norm.mpr (by simp))]
    cost := (hn.eventually hc).mono fun _ h i => h (l i)
  }
  refine ⟨P,?_⟩
  intro j
  funext σ
  simp only [probe,Packet.value_apply,P,Transfer.magnetic,spinWord,
    QFTInfra.LatticeMaximalCorrelation.translate,add_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
