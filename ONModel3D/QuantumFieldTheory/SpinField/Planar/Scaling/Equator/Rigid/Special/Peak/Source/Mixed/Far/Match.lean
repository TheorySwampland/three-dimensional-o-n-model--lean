module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Far.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Balance.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Charge.Time
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The same plane reading computes the value, the temporal tangent
and every stress flux on the small shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Far

open Filter MeasureTheory Set Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open QFTInfra.CFT (axis)
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Peak.Wall (terminal tendsto_terminal)
open Thermal.Exclusion.Detection
open Thermal.Exclusion.Detection.Mixing (Priced)
open Thermal.Exclusion.Delete.Exterior (radius_limit time_order)
open Insertion (axisSite axisPoint)
open Selection.Threshold (Fiber)
open Peak.Wall.Width (Reading)
open Axis.Purity.Insert (Grid Column)
open Selection.Network.Eliminate.Origin.Cap.Traction (Mark)
open scoped Topology InnerProductSpace

variable {u : Ultrafilter ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {hν : IsFreeBoundaryState betaChi ν} {t : ℕ → ℝ} {g : Grid hν u t}
    {X : ℕ → Observable} {m : ℕ} {z : Config 2 m} {p : ℕ → Fin m → Site}
    {P : Fiber} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (E : Radial.Forecast.Experiment u P H) {Y Z : ℕ → Observable} {x y : H} {a b B : ℝ}
    {r q : ℕ → ℕ}


open Selection.Network.Eliminate.Origin.Cap.Traction (seed fine fine_diagonal array)
open Selection.Network.Eliminate.Origin.Cap.Traction.Flux (charge enlarge)
open Radial.Forecast.Experiment (shell shell_bounds)

variable (K : Column g) (hx : Scalar u t X) (v : Fin m → Symbol) (A : Table u ν t X)
    (hP : g.Q ∈ primaryLaws ν g.F g.p) {D : ℝ}


local notation "η" => (Fin.elim0 : Fin 0 → Mark)

structure Match (D : ℝ) (z : Config 2 m) (y : H) : Prop where
  value : E.mixed 1 η 0 y = A.H _ (Fin.cons none v) (Fin.cons 0 z)
  slope : HasDerivAt (fun a => E.mixed (1/2) η 0 (E.p (1/2-a) y))
    (fderiv ℝ (Probe.scalarValue A v z) 0 (QFTInfra.CFT.axis 2)) 0
  flux : ∀ V, charge (Probe.field K hx (Fin.cons none v) (Fin.cons 0 z)) V (enlarge D) =
    charge (E.response 1 η 0 y) V (enlarge D)

theorem separated (hz : Function.Injective (Fin.cons 0 z))
    (h : ∀ j, ‖z j - axisPoint 1‖ < 1/128) (hD : 0 < D) (hR : 2^14*D < 1)
    {w : Point 2} (hw : w ∈ Radial.Forecast.Experiment.shell D) :
    Function.Injective (Fin.cons w (Fin.cons 0 z)) := by
  obtain ⟨hl,hu⟩ := shell_bounds hD hw
  refine Fin.cons_injective_iff.mpr ⟨?_,hz⟩
  rintro ⟨i,rfl⟩
  cases i using Fin.cases with
  | zero =>
    simp only [Fin.cons_zero,norm_zero] at hl
    exact hD.not_ge hl
  | succ i =>
    rw [Fin.cons_succ] at hu
    have hh := norm_sub_norm_le (axisPoint 1) (z i)
    rw [norm_sub_rev,axisPoint,Pi.norm_single] at hh
    have he := h i
    unfold axisPoint at he
    norm_num at hh
    linarith

variable [CompleteSpace H] [CompleteSpace P.E]

include hP in
set_option maxHeartbeats 800000 in
theorem recover (ha : Aligned E K X) (hz : Function.Injective (Fin.cons 0 z))
    (h : ∀ j, ‖z j - axisPoint 1‖ < 1/128) (hD : 32*E.b < D) (hR : 2^14*D < 1) :
    ∃ (Y : ℕ → Observable) (y : H) (r : ℕ → ℕ) (B : ℝ),
      Reading E.C E.N E.j Y 1 y ∧
      Tendsto (fun i => (r i:ℝ)/E.N i) u (𝓝 (1/128)) ∧
      0 < B ∧ Priced ↑u r Y B ∧ Match E K hx v A D z y := by
  let w := fun j => z j - axisPoint 1
  let p := fun i => sites t i ∘ w
  have hp : Probe.approaches u t p w := sites_limit g.tends w
  have hi : Function.Injective w := fun _ _ he =>
    (Fin.cons_injective_iff.mp hz).2 (sub_left_inj.mp he)
  have hl := radius_limit E.planes.top (by norm_num : (0:ℝ) < 1/128)
  rw [ha.scale] at hl
  obtain ⟨B,hB,hd⟩ := price v hν g.tends hx hp hi h
  have hl' : Tendsto (fun i => (⌊(1/128:ℝ) * terminal (t i)⌋₊:ℝ)/E.N i) u (𝓝 (1/128)) := by
    rw [ha.scale]
    exact hl
  obtain ⟨y,_,hy⟩ := E.planes.reads (by norm_num : (0:ℝ) < 1/128) hl' hB hd
    (show 32*((1:ℝ)/128) ≤ 1/2 by norm_num)
  have hy' := hy 1 (by norm_num)
  have hb : 256*E.b < 1/2 := by linarith only [hD,hR]
  refine ⟨_,_,_,_,hy',hl',hB,hd,result E v A hν g.tends ha.scale ha.input hp hl' hd hb hz hy',?_,?_⟩
  · have hc := curve E v A hν g.tends ha.scale ha.input hp hl' hd hb hz hx hy
    have hs := (hasDerivAt_id' (0:ℝ)).smul_const (QFTInfra.CFT.axis (d := 2) 2)
    have hf := (Probe.value_diff A v hz).hasFDerivAt
    have hs' : HasDerivAt (fun a : ℝ => a • QFTInfra.CFT.axis (d := 2) 2) (QFTInfra.CFT.axis 2) 0 := by
      simpa using hs
    exact (hf.comp_hasDerivAt_of_eq 0 hs' (by simp)).congr_of_eventuallyEq hc
  · intro V
    refine Balance.charge_congr fun x hx' => ?_
    exact tensor E hx v A hP ha hl' hd hy' hp hD hR hx'
      (separated hz h (by linarith only [hD,E.positive]) hR hx')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Far
end
