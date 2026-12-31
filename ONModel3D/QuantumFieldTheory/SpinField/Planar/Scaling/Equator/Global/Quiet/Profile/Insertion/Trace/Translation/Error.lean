module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Translation.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The discrepancy is supported off both magnetic points, so
its price is the small divergence at the inner wall, times
a volume factor and the two magnetic legs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Translation

open Critical NonGaussian Real MeasureTheory Stress.Fixed
open Selection.Observation.Estimate
open Discrete (Raw vector)
open Equator.Trace
open Selection.Speed (spacing)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {F : Frame} {m : ℕ} {Z : Difference.Tensor} {w : Site}
    {U : Raw} {B C u L J P e D : ℝ} {W : Discrete.Window 2}

theorem error (E : Count.Estimate F.ν) (hD : 0 < D)
    (hc : Gap.Compact.ProductControl F.ν D)
    (p : Count.Prepared (exp F.t) u P e F.A F.defect)
    (h : F.Reference w (Count.inner (exp F.t) u) J) (hJ : 0 ≤ J)
    (hw : 8*u ≤ ‖F.position w‖) (hL : ‖F.position w‖ + 4*u ≤ L)
    (hU : Construction.Mesh.Local F.ν U m C) (hV : F.V = vector (spacing F.t) U)
    (hv : ∀ i, IsBoundedObservable (F.V i))
    (hr : Ward.Rigid (spacing F.t) W ![0,w] (box (F.extent L)))
    (hz : W.v ![0,w] = Ward.curl Z) (hW : LocalVelocity F W u w B) :
    |Tail.gradient F.ν (spacing F.t) U (fun _ => 0) W ![0,w] / divisor F w -
      F.traceVelocity u w| ≤ 6*(27*9^3)*D^3*E.B^2*J*e*B*L^3 := by
  have hu := p.radius.1
  have hR := p.room
  have h₁ : 1 ≤ u*exp F.t := by linarith only [hR]
  have hl := h₁.trans (mul_le_mul_of_nonneg_right (by linarith only [hw,hu,hL] : u ≤ L)
    (exp_pos F.t).le)
  have he := (Rigid.Special.WallFilter.m_nonneg ..).trans p.error
  have hB := E.positive
  have hB' := (norm_nonneg _).trans hW.shift
  let K := 2*B*(D^3*E.B^2*J*e)
  have hk : 0 ≤ K := by unfold K; positivity
  have h₀ (j : Fin 3) (z : Site) :
      |discrepancy F W u w j z * F.traceRatio w (QFTInfra.LatticeMaximalCorrelation.shift z (F.defect j))| ≤ K := by
    by_cases hh : discrepancy F W u w j z = 0
    · rw [hh,zero_mul,abs_zero]
      exact hk
    have ha := hW.away hu hR hw hh
    have hm := (Rigid.Special.WallFilter.prediction_le_m _ F.defect j).trans p.error
    have ht := h.triple E hc hD ha.1 ha.2 (p.vector j).bounded (p.inner_vector j) hm
    rw [abs_mul]
    exact mul_le_mul (hW.bound j z) ht (abs_nonneg _) (by positivity)
  rw [gradient_difference E.test.free hu h₁ hL hU hV hv (fun i => (p.vector i).bounded) hr hz,
    abs_mul,abs_neg,abs_of_pos (by positivity : 0 < ((exp F.t)^3)⁻¹)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs ..).trans
    (Finset.sum_le_sum (fun j _ => (Finset.abs_sum_le_sum_abs ..).trans
      (Finset.sum_le_sum (fun z (_ : z ∈ box (F.extent L)) => h₀ j z)))))
    (by positivity : 0 ≤ ((exp F.t)^3)⁻¹)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Finset.sum_const,nsmul_eq_mul,Nat.cast_ofNat]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (extent_volume hl)
    (show 0 ≤ 3*K by positivity)).trans_eq (by unfold K; ring))
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Translation
