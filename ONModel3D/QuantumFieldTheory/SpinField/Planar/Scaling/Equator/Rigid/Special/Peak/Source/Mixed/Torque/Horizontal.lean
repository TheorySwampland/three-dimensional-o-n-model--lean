module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Shift.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Tracking
import Mathlib.Tactic.FieldSimp

/-! One transverse representative on the plane and at the stress. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Torque

open Filter MeasureTheory NonGaussian Stress.Fixed
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Displacement (step)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane (Hilbert count nested_le)
open Equator.Peak.Wall.Width (Reading)
open WallFilter.Shift (frame_rows tangent offset_wall row borel_shift)
open Axis.Purity (frame Realizes)
open Axis.Purity.Insert (Grid)
open Selection.Threshold (Fiber)
open scoped Topology

def hops (t : ℕ → ℝ) (h : ℝ) (n : ℕ) := 2 * count t h n

def trip (t : ℕ → ℝ) (h : ℝ) (i : Fin 3) (n : ℕ) := hops t h n • step i

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {u : Ultrafilter ℕ} {t : ℕ → ℝ} (g : Grid hν u t)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {h R : ℝ} {i : Fin 3}

theorem trip_limit (hh : 0 < h) (i : Fin 3) :
    Tendsto (fun n => Stress.position (g.a n) (trip t h i n)) atTop
      (𝓝 (h • QFTInfra.CFT.axis i)) := by
  have he := Real.tendsto_exp_atTop.comp g.speed
  have ht : Tendsto (fun n => (count t h n : ℝ) / (Real.exp (t n) / 2)) atTop (𝓝 h) :=
    ((tendsto_nat_floor_mul_div_atTop (R := ℝ) hh.le).comp (he.atTop_div_const zero_lt_two)).congr
      fun n => by simp only [Function.comp_apply,count,Energy.ticks,mul_comm h]
  refine (ht.smul_const (QFTInfra.CFT.axis i : Point 2)).congr fun n => ?_
  funext j
  by_cases hj : j = i
  · subst j
    simp [Stress.position,g.scale,trip,hops,step,QFTInfra.CFT.axis]
    field_simp
  · simp [Stress.position,trip,step,QFTInfra.CFT.axis,hj]

theorem horizontal (t : ℕ → ℝ) (h : ℝ) (hi : i ≠ 2) (n : ℕ) :
    trip t h i n 2 = 0 := by
  simp [trip,Stress.Fixed.Construction.Displacement.step_other hi]

variable {P : Fiber} {j : P.E → Hilbert hν (nested_le u hW) g.tends}
    (hj : Realizes (Axis.Dilation.Reality.plane hν (nested_le u hW) g.tends) P j)

attribute [-instance] WithCStarModule.instCStarModuleComplex

theorem represented {Y : ℕ → Observable} {y : Hilbert hν (nested_le u hW) g.tends}
    (hi : i ≠ 2) (hh : 0 < h) (hb : ∀ᶠ n in u, IsBoundedObservable (Y n))
    {N : ℕ → ℕ} (hy : Reading (frame hν hW g.tends hj) N j Y R y) :
    ∃ y', Reading (frame hν hW g.tends hj) N j (fun n => shift (trip t h i n) (Y n)) R y' := by
  obtain ⟨z,rfl,hz⟩ := hy
  obtain ⟨w,_,hw⟩ := frame_rows hν hW g.tends hj (h • tangent i) z
  simp only [offset_wall hi hh] at hw
  refine ⟨j w,w,rfl,fun q hq => ?_⟩
  have hl := (hz q hq).add hw
  rw [add_zero] at hl
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hl
  filter_upwards [hb] with n hn
  rw [borel_shift hn _ (horizontal t h hi n)]
  refine (dist_triangle _ (row (trip t h i n) ((frame hν hW g.tends hj).lift n z)) _).trans_eq ?_
  rw [(row _).isometry.dist_eq]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Torque
end
