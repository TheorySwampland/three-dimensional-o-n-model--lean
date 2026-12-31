module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Plate.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Plate.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Flux.Wall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! First take the lattice limit at a fixed short step. The resulting
mirror norm is exactly the error in the strong derivative at the wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn

open Filter MeasureTheory QFTInfra.Foundation
open Stress.Fixed renaming Observable → Probe
open Stress.Fixed (IsBoundedObservable)
open Wall.Separation.Patch.Analytic
open Wall.Separation.Patch.Analytic.Parallel.Experiment (Annular localAction step stencil_price)
open Wall.Separation.Patch.Analytic.Parallel.Experiment.CenterGap (steps step_price)
open Selection.Threshold (Fiber)
open Equator.Rigid.Special.Radial
open Equator.Peak.Wall.Width (Reading)
open UniqueCFT.Geometry.Wedge (Motion)
open Delete.Exterior (radius_limit)
open Detection.Mixing (borel borel_norm)
open scoped Classical Topology

namespace Flux

variable {U : Ultrafilter ℕ} {P : Fiber} [CompleteSpace P.E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {E : Forecast.Experiment U P H} {T : Fin 3 → ℕ → Probe} {s R L : ℝ}
    {f : Point 2 → ℝ} {V : ℝ → Motion H} {A B : ℝ} {x y : H}

theorem Session.invisible (h : Session E s R T) (hf : Annular s L f) (hu : s ≤ 1)
    (hc : Clock V E.p) (hw : TimeLaw E R f)
    (hL : 0 < L) (hB : 0 < B) (hx : Walk.Priced (U : Filter ℕ) E.N E.X)
    (ht : ∀ j, Widths (U : Filter ℕ) E.N 3 B (T j)) :
    Invisible (steps (U : Filter ℕ)) (E.N ∘ Prod.snd) R (defect E.N 1 T E.X s f) := by
  have hs := h.positive
  have hR : 0 < R := by linarith only [hs,h.far]
  let Z : Parallel.Experiment ℕ := ⟨E.N,E.X,E.X,E.X,T,0,0,0,0,1⟩
  let Y := localAction E.N 1 T E.X s f
  have hn := E.planes.top
  obtain ⟨m,C,_,hk⟩ := step_price Current.bounded_twist hn hx
  obtain ⟨p,A,hA,hp⟩ := hx
  obtain ⟨D,hD,hd⟩ := stencil_price (Z := Z) Current.bounded_twist one_pos hn hL hA hB hp ht
  have ha : Price (U : Filter ℕ) E.N s (p+4) D Y := hd s hs hu f hf
  have ha' : Mixing.Priced (U : Filter ℕ) (fun i => ⌊s*E.N i⌋₊) Y (D/s^(p+4)) := by
    filter_upwards [ha] with i hi
    exact ⟨hi.1,hi.2.1,(le_div_iff₀' (by positivity : 0 < s^(p+4))).mpr hi.2.2⟩
  obtain ⟨x,hx₀,hx'⟩ := E.planes.reads E.positive E.ratio E.setup.positive E.setup.priced
    (show 32*E.b ≤ R/2 by linarith only [h.small,h.far,hs])
  obtain ⟨y,hy,_⟩ := E.planes.reads hs (radius_limit hn hs)
    (by positivity : 0 < D/s^(p+4)) ha' (show 32*s ≤ R by linarith only [h.far,hs])
  have hT : ∀ᶠ i in U, ∀ j, IsBoundedObservable (T j i) :=
    eventually_all.mpr fun j => (ht j s hs hu).mono fun _ h => h.1
  have hder := h.derivative hf hT hc hw hx₀ hy
  let v (u : ℝ) := E.p (R/2-u) x
  have hv : Tendsto (fun t => ‖t⁻¹ • (v t - v 0) - y‖) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hh := (((hasDerivAt_iff_tendsto_slope.mp hder).mono_left
      (nhdsGT_le_nhdsNE 0)).sub_const y).norm
    simpa only [slope_def_module,sub_zero,sub_self,norm_zero,v] using hh
  have hread (t : ℝ) (ht : t < R/2) : Reading E.C E.N E.j E.X (R-t) (v t) := by
    have hh := hx' (R-t) (by linarith)
    rw [show R-t-R/2 = R/2-t by ring] at hh
    exact hh
  have hread₀ := hread 0 (half_pos hR)
  rw [sub_zero] at hread₀
  refine Metric.tendsto_nhds.mpr fun ε hε => eventually_curry_iff.mpr ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos hR),eventually_curry_iff.mp (hk s hs hu),
    hv.eventually_lt_const hε] with t ht' hk' hv'
  have hstep := read_step hn ht'.1 (by linarith only [ht'.2,hR] : t < R)
    (hread t ht'.2) hread₀ (E.setup.priced.mono fun _ h => h.1)
  have hdif := read_sub hstep hy (hk'.mono fun _ h => h.1) (ha.mono fun _ h => h.1)
  have hlim := hdif.norm E.j.norm_map (radius_limit hn hR)
  filter_upwards [hlim.eventually_lt_const hv',hk',ha] with i hi hi' ha₀
  have hbd : IsBoundedObservable (step t (E.N i) 2 (E.X i) - Y i) := hi'.1.sub ha₀.1
  have hdep : DependsOn (step t (E.N i) 2 (E.X i) - Y i) (box ⌊s*E.N i⌋₊ : Set Site) :=
    fun _ _ he => congrArg₂ (·-·) (hi'.2.1 he) (ha₀.2.1 he)
  have hle : ⌊s*E.N i⌋₊ ≤ ⌊R*E.N i⌋₊ := Nat.floor_mono
    (mul_le_mul_of_nonneg_right (by linarith only [hs,h.far]) (Nat.cast_nonneg _))
  dsimp only [defect,Function.comp_apply]
  rw [dist_zero_right,← borel_norm hbd hdep hle,Real.norm_of_nonneg (norm_nonneg _)]
  exact hi

end Flux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
