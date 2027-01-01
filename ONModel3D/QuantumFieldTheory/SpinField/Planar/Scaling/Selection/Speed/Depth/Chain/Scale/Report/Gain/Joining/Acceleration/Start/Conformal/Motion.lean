module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal.Direction
import Mathlib.Tactic.Abel

/-! Flow each slot by its own local scale. The Ward operator cancels the slot velocities, leaving precisely the sum of the volume rates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal

open UniqueCFT UniqueCFT.Rigidity UniqueCFT.Rigidity.Ward
open UniqueCFT.Rigidity.Profile (Config place separation)
open QFTInfra.Foundation (Point)

variable {ι E V : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : E →L[ℝ] E} {K : Kernel ι E V} {x : Config ι} {b : Point 2}

def rate (x : Config ι) (Y : Velocity) := 3 * ∑ i, Y.scale (place x i)

def changes (x : Config ι) (D : E →L[ℝ] E) (Y : Velocity) (v : ι → E) : ι → E :=
  fun i => -(Y.scale (place x i)) • D (v i)

omit [CompleteSpace E] in
theorem motion {Y : Velocity} (h : Joint K x) (hk : Holds Y D K x) (v : ι → E) :
    fderiv ℝ (Function.uncurry K) (x,v) (Y.motion x, changes x D Y v) =
      -(rate x Y) • K x v := by
  let w := changes x D Y v
  have he : ((Y.motion x,w) : Config ι × (ι → E)) =
      (Y.motion x,0) + (0,w) := by simp
  rw [he,map_add,h.deriv_motion hk,h.deriv_slots]
  simp only [w,changes,h.toSlots.smul]
  simp only [drive,slot,smul_sub,smul_smul,
    Finset.sum_sub_distrib,neg_smul,Finset.sum_neg_distrib,rate,Finset.mul_sum,Finset.sum_smul]
  simp_rw [mul_comm (3:ℝ)]
  abel

def evolved (x : Config ι) (D : E →L[ℝ] E) (v : ι → E) (b : Point 2) (i : ι) :=
  flow D (Real.log (specialDenom b (place x i))) (v i)

omit [Fintype ι] [DecidableEq ι] in
theorem evolved_deriv (hb : b ∈ domain x) (D : E →L[ℝ] E) (v : ι → E) (y : Point 2) :
    HasDerivAt (fun t : ℝ => evolved x D v (b+t • y))
      (changes (moved x b) D (generator y) (evolved x D v b)) 0 := by
  refine hasDerivAt_pi.mpr fun i => ?_
  have he := (flow_deriv' D _).scomp 0 (scale_deriv (hb i) y)
  have hf := he.clm_apply (hasDerivAt_const (0 : ℝ) (v i))
  rw [map_zero,add_zero] at hf
  simp only [zero_smul,add_zero] at hf
  exact hf

variable [Nontrivial ι]

theorem joint_deriv (hk : WardLaw D K) (hs : ∀ p ∈ (separation ι).region, Joint K p)
    (hx : x ∈ (separation ι).region) (hb : b ∈ domain x) (v : ι → E) (y : Point 2) :
    HasDerivAt (fun t : ℝ => K (moved x (b+t • y)) (evolved x D v (b+t • y)))
      (-(rate (moved x b) (generator y)) • K (moved x b) (evolved x D v b)) 0 := by
  have h := separated hx hb
  have hd := (hs _ h).diff (evolved x D v b)
  have he := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((moved_deriv hb y).prodMk (evolved_deriv hb D v y)) (by simp)
  rw [motion (hs _ h) (hk _ h (generator y))] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal
end
