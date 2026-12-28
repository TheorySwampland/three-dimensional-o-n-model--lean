module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Combination

/-! The one-cell magnetic partition and the zero exterior
coefficient give an exact null preparation. -/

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

namespace Gibbs

open Selection.Threshold (Fiber)
open Positive.Cross (Frame)
open Cross.Plane (State)
open Split (Mask)
open Disk.Cone (Realizes Member)

variable {ι : Type*} {l : Filter ι} {d : ι → ℕ} {S : ∀ i, Mask (d i)}
  {P : Fiber} {F : Frame P l} {v w : ι → State}

def Bin.one (S : Mask h) : Bin S (Fin 1) where
  label _ := 0
  measurable j := by
    rw [Subsingleton.elim j 0,show {p : Split.Outer S × Config (Split.Core S) |
      (0:Fin 1) = 0} = Set.univ by ext; simp]
    exact MeasurableSet.univ

theorem Bin.one_gate (S : Mask h) (j : Fin 1) (x : State) :
    (Bin.one S).gate j x = x := by
  apply Cross.Plane.embed.injective
  apply Lp.ext
  filter_upwards [Cross.Plane.agrees ((Bin.one S).gate j x),Cross.Plane.agrees x,
    (Bin.one S).gate_ae j x] with σ ha hb hc
  rw [ha,hb,hc]
  exact Set.indicator_of_mem (show σ ∈ (Bin.one S).event j from Subsingleton.elim (0:Fin 1) j) _

theorem Represents.zero : Represents F S (fun _ => 0) := by
  intro ε he
  let b i := Bin.one (S i)
  refine ⟨1,b,?_,.of_forall fun i => ?_⟩
  · intro j x hx
    simp only [b,Bin.one_gate]
    exact hx
  let U : Fin 1 → Exterior (d i) := fun _ => ⟨0,fun _ _ _ => rfl⟩
  refine ⟨U,?_⟩
  have hz : (b i).blend U origin = 0 := by
    apply Cross.Plane.embed.injective
    rw [map_zero]
    apply Lp.ext
    filter_upwards [(b i).blend_ae U origin,Lp.coeFn_zero ℝ 2 vacuum] with σ hs ht
    rw [hs,ht,Pi.mul_apply]
    exact zero_mul _
  rw [hz,dist_self]
  exact he.le

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
