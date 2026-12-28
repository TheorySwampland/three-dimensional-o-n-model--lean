module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Span

/-! A single measurable square event is a two-cell partition for
every choice of rim, independently of the angular frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs.Bin

open Split (Mask separate)
open Cross.Plane (State value agrees)

variable (S : Mask h) {E : Set (Config (Patch h))} (hE : MeasurableSet E)

def splitEvent : Bin S (Fin 2) where
  label p := if (separate S).symm p ∈ E then 0 else 1
  measurable j := by
    have hh := hE.preimage (separate S).symm.continuous.measurable
    exact measurableSet_eq_fun (measurable_const.ite hh measurable_const) measurable_const

theorem event_zero : (splitEvent S hE).event 0 = coord h ⁻¹' E := by
  ext σ
  simp [event,cell,splitEvent]

theorem event_one : (splitEvent S hE).event 1 = (coord h ⁻¹' E)ᶜ := by
  ext σ
  simp [event,cell,splitEvent]

theorem partition (x : State) :
    (splitEvent S hE).gate 1 x = x - (splitEvent S hE).gate 0 x := by
  let b := splitEvent S hE
  apply Cross.Plane.embed.injective
  rw [map_sub]
  apply Lp.ext
  filter_upwards [agrees (b.gate 1 x),agrees (b.gate 0 x),agrees x,b.gate_ae 0 x,
    b.gate_ae 1 x,Lp.coeFn_sub (Cross.Plane.embed x) (Cross.Plane.embed (b.gate 0 x))]
    with σ ha hb hc h₀ h₁ he
  rw [he,Pi.sub_apply,ha,hb,hc,h₀,h₁]
  unfold b
  rw [event_zero,event_one]
  by_cases hm : σ ∈ coord h ⁻¹' E <;> simp only [hm,Set.indicator,Set.mem_compl_iff] <;> simp

def selected (U : Exterior h) (j : Fin 2) : Exterior h :=
  if j = 0 then U else ⟨0,fun _ _ _ => rfl⟩

theorem select (U : Exterior h) (x : State) :
    (splitEvent S hE).blend (selected U) x = outside U ((splitEvent S hE).gate 0 x) := by
  let b := splitEvent S hE
  apply Cross.Plane.embed.injective
  apply Lp.ext
  filter_upwards [b.blend_ae (selected U) x,outside_ae U (b.gate 0 x),b.gate_ae 0 x,
    agrees x] with σ ha hb hc hx
  rw [ha,hb,Pi.mul_apply,Pi.mul_apply,hc,hx]
  unfold b
  rw [event_zero]
  by_cases hm : coord h σ ∈ E <;> simp [sample,index,splitEvent,selected,hm]

end Gibbs.Bin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
