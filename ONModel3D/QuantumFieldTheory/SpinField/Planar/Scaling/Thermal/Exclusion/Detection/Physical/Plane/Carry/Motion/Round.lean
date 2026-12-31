module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Motion.Continue

/-! Round the two heights independently at the endpoint. In the
initial rectangle round the midpoint and the half-distance as in
the physical experiment. Only the lower height needs two choices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn.Flux.Axis

open Filter QFTInfra.Foundation
open Wall.Separation.Patch.Analytic
open Stress.Fixed renaming Observable → Probe
open scoped Topology

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {W X Y : ι → Probe}
    {T : Fin 3 → ι → Probe} {U : Ultrafilter ι} {C t e d : ℝ}

def high (N : ι → ℕ) (d v u : ℝ) (i : ι) : ℤ :=
  if u = d then ⌊u*N i⌋ else ⌊(u+v)/2*N i⌋ + 1 + ⌊(u-v)/2*N i⌋

def low (N : ι → ℕ) (r : ℤ) (v : ℝ) (i : ι) : ℤ :=
  ⌊v*N i⌋ + if v = 0 then 0 else r

theorem high_limit (hn : Tendsto N l atTop) (v u : ℝ) : Limit l N (high N d v u) u := by
  have hn' : Tendsto (fun i => (N i:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  by_cases hu : u = d
  · simpa only [high,ite_eq_left hu,Limit] using Walk.rounded hn' u
  have hr : Tendsto (fun i => (1:ℝ)/N i) l (𝓝 0) := tendsto_const_nhds.div_atTop hn'
  have h := ((Walk.rounded hn' ((u+v)/2)).add hr).add (Walk.rounded hn' ((u-v)/2))
  rw [show (u+v)/2 + 0 + (u-v)/2 = u by ring] at h
  simpa only [high,ite_eq_right hu,Limit,Int.cast_add,Int.cast_one,add_div] using h

theorem low_limit (hn : Tendsto N l atTop) (r : ℤ) (v : ℝ) : Limit l N (low N r v) v := by
  have hn' : Tendsto (fun i => (N i:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have hr : Tendsto (fun i => ((if v = 0 then 0 else r : ℤ):ℝ)/N i) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn'
  simpa only [low,Limit,Int.cast_add,add_div,add_zero] using (Walk.rounded hn' v).add hr

def bottom (N : ι → ℕ) (u v : ℝ) (i : ι) : ℤ :=
  ⌊(u+v)/2*N i⌋ + 1 - ⌊(u-v)/2*N i⌋

theorem floor_choice (a b : ℝ) :
    ⌊a+b⌋ + 1 - ⌊b⌋ = ⌊a⌋ + 1 ∨ ⌊a+b⌋ + 1 - ⌊b⌋ = ⌊a⌋ + 2 := by
  have h₁ : ⌊a⌋ + ⌊b⌋ ≤ ⌊a+b⌋ := by
    apply Int.le_floor.mpr
    rw [Int.cast_add]
    exact add_le_add (Int.floor_le _) (Int.floor_le _)
  have h₂ : ⌊a+b⌋ < ⌊a⌋ + ⌊b⌋ + 2 := by
    apply Int.floor_lt.mpr
    push_cast
    linarith [Int.lt_floor_add_one a,Int.lt_floor_add_one b]
  omega

theorem choice (N : ι → ℕ) (U : Ultrafilter ι) (u v : ℝ) (hv : 0 < v) :
    bottom N u v =ᶠ[(U : Filter ι)] low N 1 v ∨ bottom N u v =ᶠ[(U : Filter ι)] low N 2 v := by
  apply Ultrafilter.eventually_or.mp
  refine .of_forall fun i => ?_
  simp only [bottom,low,ite_eq_right hv.ne']
  rw [show (u+v)/2*N i = v*N i + (u-v)/2*N i by ring]
  exact floor_choice _ _

theorem Path.finish (h : Path U N W X Y t) (hc : Contour U N T C)
    (ht : 0 < t) (he : 0 < e) (he' : e ≤ t) (hd : t < d)
    (hstart : ∀ u ∈ Set.Ioo t (t+e), ∀ v ∈ Set.Ioo (t-e) t,
      Tendsto (pair W X Y (high N d v u) (bottom N u v)) (U : Filter ι) (𝓝 0)) :
    Tendsto (pair W X Y (fun i => ⌊d*N i⌋) (fun _ => 0)) (U : Filter ι) (𝓝 0) := by
  have hh : low N 1 0 = fun _ => 0 := by funext i; simp [low]
  rw [← hh]
  refine h.extend hc ht he he' hd (high_limit (d := d) h.grows) (low_limit h.grows 1)
    (low_limit h.grows 2) (fun v => by funext i; simp [high]) (by funext i; simp [low]) ?_
  intro u hu v hv
  rcases choice N U u v (by linarith [hv.1]) with ha|ha
  · left
    refine (hstart u hu v hv).congr' ?_
    filter_upwards [ha] with i hi
    simp only [pair,hi]
  right
  refine (hstart u hu v hv).congr' ?_
  filter_upwards [ha] with i hi
  simp only [pair,hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn.Flux.Axis
end
