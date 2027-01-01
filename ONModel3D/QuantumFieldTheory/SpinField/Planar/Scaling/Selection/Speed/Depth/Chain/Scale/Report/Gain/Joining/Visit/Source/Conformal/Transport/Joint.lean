module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Conformal.Transport.Motion
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Moving the insertion slots by the opposite logarithmic velocity cancels each non-scalar term in the Ward equation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis.Mixed.Moving

open UniqueCFT.Rigidity.Ward
open UniqueCFT.Rigidity.Profile (place separation Config)
open QFTInfra.Foundation (Point radius)
open QFTInfra.CFT (inversion)
open Stress.Geometry (radius_sq radius_pos)
open Stress.Insertion.Radial (inv_twice inv_injective inv_radius)
open Filter Finset
open scoped Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable {ι E : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : E →L[ℝ] E} {K : UniqueCFT.Rigidity.Ward.Kernel ι E V} {x : Config ι} {Y : Velocity}

theorem derivative (h : Joint K x) (hk : Holds Y D K x) (v : ι → E) :
    fderiv ℝ (Function.uncurry K) (x,v)
      (Y.motion x,fun i => -Y.scale (place x i) • D (v i)) =
      (3 * ∑ i, -Y.scale (place x i)) • K x v := by
  have he : ((Y.motion x,fun i => -Y.scale (place x i) • D (v i)) : Config ι × (ι → E)) =
      (Y.motion x,0) + (0,fun i => -Y.scale (place x i) • D (v i)) := by simp
  rw [he,map_add,h.deriv_motion hk,h.deriv_slots,drive,← Finset.sum_add_distrib,
    Finset.mul_sum,Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.smul,slot,neg_smul,smul_sub,smul_smul,mul_neg,neg_smul,
    mul_comm (3:ℝ) (Y.scale _)]
  abel

variable [CompleteSpace E] {t : ℝ}

theorem linear_flow (D : E →L[ℝ] E) (v : E) {f : ℝ → ℝ} {b : ℝ}
    (h : HasDerivAt f b t) :
    HasDerivAt (fun u => flow D (f u) v) (b • D (flow D (f t) v)) t := by
  have hf := ((flow_deriv' D _).scomp t h).clm_apply (hasDerivAt_const t v)
  rw [map_zero,add_zero] at hf
  exact hf

def carried (D : E →L[ℝ] E) (K : UniqueCFT.Rigidity.Ward.Kernel ι E V) (v : ι → E)
    (x : Config ι) (u : ι → ℝ) : V :=
  Real.exp (-(3 * ∑ i, u i)) • K x (fun i => flow D (u i) (v i))

theorem motion {z : ℝ → Config ι} {u : ℝ → ι → ℝ}
    (h : Joint K (z t)) (hk : Holds Y D K (z t))
    (hz : HasDerivAt z (Y.motion (z t)) t)
    (hu : ∀ i, HasDerivAt (fun s => u s i) (-Y.scale (place (z t) i)) t)
    (v : ι → E) :
    HasDerivAt (fun s => carried D K v (z s) (u s)) 0 t := by
  let w (s : ℝ) (i : ι) := flow D (u s i) (v i)
  have hw : HasDerivAt w (fun i => -Y.scale (place (z t) i) • D (w t i)) t :=
    hasDerivAt_pi.mpr fun i => linear_flow D (v i) (hu i)
  have hd := (h.diff (w t)).hasFDerivAt.comp_hasDerivAt t (hz.prodMk hw)
  rw [derivative h hk] at hd
  have hf := (((HasDerivAt.fun_sum (u := univ) fun i _ => hu i).const_mul 3).neg.exp).smul hd
  refine hf.congr_deriv ?_
  rw [smul_smul,mul_neg,neg_smul]
  exact add_neg_cancel _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis.Mixed.Moving
end
