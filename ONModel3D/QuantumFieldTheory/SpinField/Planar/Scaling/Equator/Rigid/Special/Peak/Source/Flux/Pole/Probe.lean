module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Pole.Contract
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A stress probe and the enclosed scalar fit under one wall.
The two degrees three give a sixth power in its initial price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux.Pole

open QFTInfra.Foundation Critical NonGaussian Filter MeasureTheory
open Stress.Fixed (Observable IsBoundedObservable prediction prediction_finsetSum_le prediction_smul)
open Stress.Fixed.Construction.Mesh.Root (CubeAction)
open Stress.Fixed.Gap (pairing)
open WallFilter.Average (act)
open Thermal.Exclusion.Detection.Mixing (Priced)
open scoped Topology

open Axis.Purity.Insert (Grid Column)
open Selection.Network.Mobius (Table)
open Selection.Network.Eliminate.Origin.Cap.Traction (scaled scaled_ball)
open Selection.Network.Eliminate.Origin.Cap.Traction.Remote (Box)
open Stress.Fixed (tendsto_radius_steps)
open Thermal.Exclusion.Delete.Exterior.Motion (WallCost)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {u : Ultrafilter ℕ} {t : ℕ → ℝ} {g : Grid hν u t}
    (K : Column g) {d C A e : ℝ} {x : Point 2}

def probe (x : Point 2) (e : ℝ) (i j : Fin 3) : ℕ → Observable :=
  g.read g.cell (Table.place x (Selection.Network.Eliminate.Origin.Cap.Traction.scaled K.Δ e (K.table i j)))

theorem probe_cost (hc : WallCost C) (hC : 0 < C) (hd : 0 < d)
    (X : Box u g.a) (hx : X.point = 0) (hs : X.size = d/64) (hb : X.bound = A/(d/64)^3)
    (hl : d ≤ ‖x‖) (hu : ‖x‖ ≤ 2*d) (he : 0 < e) (he' : 2*e < d/64) (i j : Fin 3) :
    Priced ↑u (wall t (4*d)) (X.placed * probe K x e i j)
      ((C^2*A*2*K.M*64^6)/d^6) := by
  have hM := K.templates.size.2.2.1
  have hB : 0 < d/64 := by positivity
  have h₄ : 0 < 4*d := by positivity
  let m := g.mesh g.follows_cell hB.le
  have hz := scaled_ball K.templates i j he he'
  have hp := K.templates.price i j e he _ he'
  have hε : 0 < K.M/(d/64)^(3:ℝ) := by positivity
  let Y := Box.probe hν m g.large x hB hz hp hε
  have hxy : 10*(X.size+Y.size) < dist X.point Y.point := by
    change 10*(X.size+d/64) < dist X.point x
    rw [hx,hs,dist_zero_left]
    linarith
  have hq := wall_scale g h₄
  have hr := (tendsto_radius_steps g.vanishing h₄ (p := wall t (4*d)) hq).eventually_gt_atTop 0
  have hh := Box.pair X Y hc hC hxy (g.vanishing.mono_left g.large)
    (q := wall t (4*d)) (hq.mono_left g.large) (hr.filter_mono g.large)
    (by rw [hx,hs,norm_zero]; linarith)
    (by change ‖x‖ + 4*(d/64) < 4*d; linarith)
  have heq : Y.placed = probe K x e i j := Box.probe_placed hν m g.large x hB hz hp hε
  have hv : Y.bound = 2 * (K.M/(d/64)^3) := by
    change K.M/(d/64)^(3:ℝ) + K.M/(d/64)^(3:ℝ) = _
    rw [two_mul,← Real.rpow_natCast _ 3]
    norm_num
  have hm : C^2 * (X.bound * Y.bound) = C^2*A*2*K.M*64^6/d^6 := by
    rw [hb,hv]
    field_simp
  rw [← heq,← hm]
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux.Pole
end
