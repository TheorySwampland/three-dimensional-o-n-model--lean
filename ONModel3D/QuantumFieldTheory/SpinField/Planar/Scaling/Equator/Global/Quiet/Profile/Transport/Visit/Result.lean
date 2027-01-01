module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Visit.Station
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniformize the two Ward estimates over all valid samples. The compact
neighbourhood and all monitoring choices remain those of the input scene. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward.Visit

open Filter Real Set
open Critical NonGaussian MeasureTheory Stress.Fixed
open Peak Peak.Curvature
open Rigid.Special.Final (Scene Rates)
open Selection.Speed (spacing)
open Selection.Observation.Estimate.Discrete (Raw vector)
open Insertion (Frame Entries)
open Frame (Shell)
open Growth (Scales Record Layout Station Reserve)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {x : Scene hν hS hp} {z : ℕ → Sample} {s : Scales}
    {B K J C L A α : ℝ} {i : ℕ}

def result (x : Scene hν hS hp) (B δ : ℝ) (r : Rates) (z : Sample) :=
  let M := x.depth z.L z.R z.j
  let E := exp (8*δ*r.b₂*M)
  Estimate (x.frame r z.L z.R z.j) (x.window r z.L z.R z.j) B E M (1/E)

set_option maxHeartbeats 900000 in
theorem deep (x : Scene hν hS hp) (hB : 0 < B) (c : Costs ν) (Λ : Shell ν B x.initial.g)
    {P δ δ₀ : ℝ} {k n : ℕ} (hc : Screening ν P C k n)
    (h : Growth.Choice c x.initial.g P Λ.σ δ δ₀)
    (r : Rates) (hr : x.Room r δ₀ 8) :
    x.Deep (result x B δ r) := by
  apply x.deep
  intro z hz ht hv
  let M i := atStep x.sampleTest (z i)
  have hm : Tendsto M atTop atTop := tendsto_atStep hz ht
  have hw : Growth.Space x.initial.g r δ₀ := hr
  let s := Growth.plan M hm h hw
  have h₁ : Track x z s := by
    refine ⟨hz,ht,hv,fun _ => rfl,?_⟩
    change 64*r.b ≤ x.initial.g.c
    exact (mul_le_mul_of_nonneg_left hr.exponent.2 (by norm_num : (0:ℝ) ≤ 64)).trans h.source
  have h₂ := h₁.estimate hB.le c Λ hc (Growth.reserve hm h hw) hr.factor r.b_f
  filter_upwards [h₂] with i hi
  have he : x.frame r (z i).L (z i).R (z i).j = current x z s i := by
    change Growth.chart ν (time z i) (exp (-r.b*M i)) (scalarAt x z i) (vectorAt x z i) =
      Growth.chart ν (time z i) (exp (-(r.b*M i))) (scalarAt x z i) (vectorAt x z i)
    rw [neg_mul]
  unfold result
  rw [he]
  exact hi

set_option maxHeartbeats 900000 in
theorem base (x : Scene hν hS hp) (hB : 0 < B) :
    Rigid.Special.Final.Variation.BaseAt x B := by
  obtain ⟨c⟩ := costs hν
  obtain ⟨Λ,_,_⟩ := Frame.shell hν hB.le x.initial.g one_pos one_pos
  obtain ⟨P,C,k,n,hc⟩ := screening hν
  obtain ⟨δ,δ₀,h⟩ := Growth.choice c x.initial.g hc.power Λ.holder.1
  refine ⟨δ,h.first,δ₀,h.second,8,by norm_num,fun r hr => ?_⟩
  obtain ⟨η,hη,N,hw⟩ := deep x hB c Λ hc h r hr
  exact ⟨1,le_rfl,N,η,hη,hw⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward.Visit
end
