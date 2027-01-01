module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal.Motion
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp

/-! The special conformal pullback of a Ward kernel is differentiable and has zero directional derivatives on the whole admissible domain. -/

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

def weight (x : Config ι) (b : Point 2) : ℝ :=
  Real.exp (-3 * ∑ i, Real.log (specialDenom b (place x i)))

def pull (D : E →L[ℝ] E) (K : Kernel ι E V) (x : Config ι) (v : ι → E) (b : Point 2) :=
  weight x b • K (moved x b) (evolved x D v b)

omit [DecidableEq ι] in
theorem weight_deriv (hb : b ∈ domain x) (y : Point 2) :
    HasDerivAt (fun t : ℝ => weight x (b+t • y))
      (weight x b * rate (moved x b) (generator y)) 0 := by
  have hs := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => scale_deriv (hb i) y
  have he := (hs.const_mul (-3)).exp
  simpa only [weight,rate,place_moved,zero_smul,add_zero,Finset.sum_neg_distrib,neg_mul_neg]
    using he

variable [Nontrivial ι]

theorem pull_deriv (hk : WardLaw D K) (hs : ∀ p ∈ (separation ι).region, Joint K p)
    (hx : x ∈ (separation ι).region) (hb : b ∈ domain x) (v : ι → E) (y : Point 2) :
    HasDerivAt (fun t : ℝ => pull D K x v (b+t • y)) 0 0 := by
  refine ((weight_deriv hb y).smul (joint_deriv hk hs hx hb v y)).congr_deriv ?_
  simp only [zero_smul,add_zero,smul_smul,smul_neg,neg_smul,neg_add_cancel]

theorem pull_diff (hs : ∀ p ∈ (separation ι).region, Joint K p)
    (hx : x ∈ (separation ι).region) (hb : b ∈ domain x)
    (D : E →L[ℝ] E) (v : ι → E) : DifferentiableAt ℝ (pull D K x v) b := by
  have hd (i : ι) : DifferentiableAt ℝ (fun t => specialDenom t (place x i)) b := by
    unfold specialDenom sqLength dotProduct
    fun_prop
  have hl (i : ι) := (hd i).log (hb i).ne'
  have hm : DifferentiableAt ℝ (moved x) b := by
    apply differentiableAt_pi.mpr
    intro i
    have h := ((hd i.1).inv (hb i.1).ne').smul
      ((differentiableAt_const (place x i.1)).sub
        (differentiableAt_id.const_smul (sqLength (place x i.1))))
    exact differentiableAt_pi.mp h i.2
  have hv : DifferentiableAt ℝ (evolved x D v) b :=
    differentiableAt_pi.mpr fun i =>
      (flow_vector D _ (v i)).differentiableAt.comp b (hl i)
  have hw : DifferentiableAt ℝ (weight x) b := by
    unfold weight
    fun_prop
  have he := ((hs _ (separated hx hb)).diff (evolved x D v b)).comp b (hm.prodMk hv)
  exact hw.smul he

theorem pull_const (hk : WardLaw D K) (hs : ∀ p ∈ (separation ι).region, Joint K p)
    (hx : x ∈ (separation ι).region) (hb : b ∈ domain x) (v : ι → E) :
    pull D K x v b = K x v := by
  have ho : IsOpen (domain x) := isClosed_compl_iff.mp (finite_poles x).isClosed
  have hd (a : Point 2) (ha : a ∈ domain x) := pull_diff hs hx ha D v
  have he : (domain x).EqOn (fderiv ℝ (pull D K x v)) 0 := by
    intro a ha
    apply ContinuousLinearMap.ext
    intro y
    have ht := ((hasDerivAt_id' (0:ℝ)).smul_const y).const_add a
    rw [one_smul] at ht
    exact ((hd a ha).hasFDerivAt.comp_hasDerivAt_of_eq 0 ht (by simp)).unique
      (pull_deriv hk hs hx ha v y)
  have hc := ho.is_const_of_fderiv_eq_zero (connected x).isPreconnected
    (fun a ha => (hd a ha).differentiableWithinAt) he hb (domain_zero x)
  have hv : evolved x D v 0 = v := by
    funext i
    simp [evolved,specialDenom,sqLength]
  have hw : weight x 0 = 1 := by simp [weight,specialDenom,sqLength]
  unfold pull at hc
  rwa [hv,hw,moved_zero,one_smul] at hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal
end
