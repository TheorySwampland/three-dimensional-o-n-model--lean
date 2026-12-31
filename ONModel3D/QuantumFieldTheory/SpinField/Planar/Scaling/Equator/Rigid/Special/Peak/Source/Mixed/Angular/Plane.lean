module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angular.Fourth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Shift.Read
import Mathlib.Tactic.Positivity

/-! A slow secant and the single-site derivative agree on remote
planes. Here the error is measured in a mirror norm, so no initial
prediction of the single-site derivative is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angular

open Filter Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open Thermal.Exclusion.Delete.Exterior (radius_limit time_order)
open Thermal.Exclusion.Detection.Mixing (Priced borel)
open Thermal.Exclusion.Wall.Separation.Patch.Analytic (borel_sub)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Peak.Wall.Width (Reading)
open Selection.Threshold (Fiber)
open WallFilter (grad borel_smul)
open WallFilter.Shift (self_ratio)
open Displacement (stepCost)
open scoped Topology

variable {u : Ultrafilter ℕ} {N m q : ℕ → ℕ} {X : ℕ → Observable} {k : Fin 3} {t U : ℝ}

theorem secant_distance (ht : Current.BoundedTwist) (hn : Tendsto N u atTop)
    (hm : ∀ i, 0 < m i) (hl : Tendsto (fun i => (m i:ℝ)/N i) u (𝓝 0))
    (hX : Priced ↑u N X U) (hU : 0 < U) (hk : k ≠ 2)
    (hs : 11 < t) (hq : Tendsto (fun i => (q i:ℝ)/N i) u (𝓝 t)) :
    Tendsto (fun i => dist (borel (q i) (secant N m X k i))
      (borel (q i) (grad (N i) (X i) k))) u (𝓝 0) := by
  obtain ⟨D,hD,hd⟩ := WallGate.cost_inner ht
  have h₁ : Tendsto (fun i => ((11*N i:ℕ):ℝ)/N i) u (𝓝 11) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_one,mul_div_assoc] using
      (self_ratio hn).const_mul 11
  have hv := ((self_ratio hn).mul hl).mul_const (stepCost^2 * (D*U))
  rw [mul_zero,zero_mul] at hv
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hv
  filter_upwards [hX,hn.eventually_ge_atTop 2,(time_order hn h₁ hq hs).1]
    with i hi hN hq'
  have hw := (Shell.mirror_le_prediction_bounded NonGaussian.Threshold.free_at_chi
    (show 0 < N i by omega) hD (hd _ hN) hi.1 hi.2.1 (show 8*N i < 9*N i by omega)).trans
    (mul_le_mul_of_nonneg_left hi.2.2 hD.le)
  have hb : IsBoundedObservable (QFTInfra.LatticeMaximalCorrelation.shift
      (m i • Displacement.step k) (X i)) := hi.1.translate _
  rw [secant,borel_smul (hb.sub hi.1),borel_sub hb hi.1,dist_comm]
  exact WallFilter.Shift.secant hk (by omega : 0 < N i) hi.1 hi.2.1 hq'.le
    (mul_pos hD hU).le hw (Nat.cast_nonneg _) (hm i)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P : Fiber} {C : Frame P (u : Filter ℕ)} {j : P.E →ₗᵢ[ℝ] H} {x : H}

theorem secant_plane (ht : Current.BoundedTwist) (hn : Tendsto N u atTop)
    (hm : ∀ i, 0 < m i) (hl : Tendsto (fun i => (m i:ℝ)/N i) u (𝓝 0))
    (hX : Priced ↑u N X U) (hU : 0 < U) (hk : k ≠ 2)
    (hs : 11 < t) (hx : Reading C N j (fun i => grad (N i) (X i) k) t x) :
    Reading C N j (secant N m X k) t x := by
  obtain ⟨z,hz,hw⟩ := hx
  refine ⟨z,hz,fun q hq => ?_⟩
  have hv := (secant_distance ht hn hm hl hX hU hk hs hq).add (hw q hq)
  rw [add_zero] at hv
  exact squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_triangle _ _ _) hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angular
end
