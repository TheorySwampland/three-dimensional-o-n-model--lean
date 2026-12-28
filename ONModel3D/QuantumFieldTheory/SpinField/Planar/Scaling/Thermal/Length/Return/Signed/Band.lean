module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Flow.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Signed.Band

/-! Probe support and separation on a common mesh. Only the geometric
part of the moving stack conditions is used in this step. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Signed

open Collision QFTInfra.Foundation
open Collision.Projection (region band)
open Collision.Ring (Stack)
open Pole (remote)

export FirstZero.Orbit.Signed (probe_clear)

variable {ν : Path} {z : UnitFn} {Γ : Ring.Gauge} {R δ : ℝ} {Q : BudgetAt ν z Γ}
    {W : Peak.Windows} {hδ : 0 < δ} {S : Stack}

private theorem outside (hf : FitsAt Q (band W R hδ) S) (j : Fin S.length)
    {y : Point 2} (hy : y ∈ (S.zone j).region) : y ∉ region W R := by
  intro hm
  have hd := (hf.safe j).away y hm y hy
  exact (half_pos (band W R hδ).pos).not_ge (hd.trans_eq (dist_self _))

theorem probe_away_at (hf : FitsAt Q (band W R hδ) S) {x : Point 2} (hx : x ∈ W.second.region)
    (j : Fin S.length) {y : Point 2} (hy : y ∈ (S.zone j).region) : W.r ≤ dist x y := by
  change dist x W.g ≤ 2*W.r at hx
  by_contra! hd
  exact outside hf j hy (Or.inl (Metric.mem_closedBall.mpr
    (by linarith only [hx,hd,dist_triangle_left y W.g x])))

theorem remote_away_at (hf : FitsAt Q (band W R hδ) S) {x : Point 2}
    (hx : dist x (remote R) ≤ W.r) (j : Fin S.length) {y : Point 2}
    (hy : y ∈ (S.zone j).region) : W.r ≤ dist x y := by
  by_contra! hd
  exact outside hf j hy (Or.inr (Metric.mem_closedBall.mpr
    (by linarith only [hx,hd,dist_triangle_left y (remote R) x])))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Signed
