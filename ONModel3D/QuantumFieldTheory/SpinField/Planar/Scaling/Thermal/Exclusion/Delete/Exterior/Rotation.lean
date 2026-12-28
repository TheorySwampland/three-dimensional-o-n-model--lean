module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Bounds
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Orbit

/-! Quarter-turn symmetrization of the distant lattice preparation.
Uniform comparison is retained for the same physical radii, including when
the test varies with the point width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Detection.Mixing (average averaged orbit orbit_prediction orbit_bounded orbit_depends
  average_dual average_depends average_turn turn)

variable {ι κ : Type*} {l : Filter ι} {m : Filter κ} {N : ι → ℕ}
  {V : ℝ → κ → ι → Wall.Observable} {d C L s : ℝ}
  {P : ℝ × κ × ι → Wall.Pair} {a : κ → ℝ} {X : κ → ι → Wall.Observable}

def projected (V : ℝ → κ → ι → Wall.Observable) (y : ℝ) (z : κ) (j : ι) :=
  average (V y z j)

theorem projected_pairing {F : ι → Observable} (y : ℝ) (z : κ × ι)
    (hF : IsBoundedObservable (F z.2)) :
    pairing F (projected V) y z = pairing (fun j => orbit (F j)) V y z :=
  average_dual hF

theorem projected_evaluate {F : Observable} (hF : IsBoundedObservable F)
    (y : ℝ) (ε : κ) (j : ι) :
    evaluate (projected V) d y ε j F = evaluate V d y ε j (orbit F) :=
  congrArg (y ^ (2*d) * ·) (average_dual hF)

theorem Probe.orbit {F : ι → Observable} (h : Probe l N s F) (hn : Tendsto N l atTop)
    (hs : 0 < s) : Probe l N s (fun j => Detection.Mixing.orbit (F j)) := by
  filter_upwards [h,((tendsto_nat_floor_mul_atTop _ hs).comp hn).eventually
    (eventually_gt_atTop 0)] with j hj hj'
  exact ⟨orbit_bounded hj.1,orbit_depends hj.2.1,
    (orbit_prediction hj.1 hj.2.1 hj').trans hj.2.2⟩

theorem Decay.projected (h : Decay l m N V d C L) (hn : Tendsto N l atTop) :
    Decay l m N (Exterior.projected V) d C L := by
  refine ⟨h.positive,fun s hs F hf y hy hy' => ?_⟩
  obtain ⟨c,hc,hd⟩ := h.bound s hs _ (hf.orbit hn hs) y hy hy'
  refine ⟨c,hc.congr' ?_,hd⟩
  exact eventually_curry_iff.mpr (.of_forall fun ε =>
    hf.mono fun j hj => (projected_pairing (V := V) (F := F) y (ε,j) hj.1).symm)

theorem Compare.projected (h : Compare l m N V d) (hn : Tendsto N l atTop) :
    Compare l m N (Exterior.projected V) d := by
  intro s hs ε he
  have hh : ∀ᶠ z in m.curry l, 0 < ⌊s * N z.2⌋₊ :=
    eventually_curry_iff.mpr (.of_forall fun _ =>
      ((tendsto_nat_floor_mul_atTop _ hs).comp hn).eventually (eventually_gt_atTop 0))
  filter_upwards [h s hs ε he] with y hy
  filter_upwards [hy] with t ht
  filter_upwards [ht,hh] with z hz hpos F hF hd hp
  rw [projected_evaluate hF,projected_evaluate hF]
  exact hz _ (orbit_bounded hF) (orbit_depends hd) ((orbit_prediction hF hd hpos).trans hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
