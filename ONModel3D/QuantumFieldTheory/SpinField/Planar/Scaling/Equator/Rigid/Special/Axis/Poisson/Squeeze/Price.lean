module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Squeeze.Tangent
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Squeeze.Jet
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Squeeze.Phase
import Mathlib.Analysis.Calculus.Deriv.Prod


/-! A chain rule for all endpoint jets along an arbitrary differentiable path. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson

open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace Squeeze

variable {G H K : Plane → ℂ} {δ L a s : ℝ} {F : Row} {p : Plane}

theorem Pairing.path (h : Pairing G H K p) {A S : ℝ → ℝ} {α σ t : ℝ}
    (ht : (A t,S t) = p) (hu : HasDerivAt A α t) (hv : HasDerivAt S σ t) :
    HasDerivAt (fun r => G (A r,S r)) (α • H p + σ • K p) t := by
  subst p
  have he := h.tangent.comp_hasDerivAt t (hu.prodMk hv)
  refine he.congr_deriv ?_
  rw [show (α,σ) = α • ((1,0):Plane) + σ • ((0,1):Plane) by ext <;> simp,
    map_add,map_smul,map_smul,h.left,h.right]

theorem Box.entry (h : Box δ L F) (ha : |a| < δ) (i j : ℕ) (s : ℝ) :
    price (row F i j) (a,s) =
      iteratedDeriv j (fun t => transform
        (fun y => iteratedDeriv i (fun u => F (u,y)) a) (Real.exp t)) s := by
  induction j generalizing s with
  | zero =>
    rw [iteratedDeriv_zero]
    change transform (fun x => row F i 0 (a,x)) _ = _
    simp_rw [h.coordinates ha i]
  | succ j ih =>
    have hd := ((h.rows i j).tangent (p := (a,s)) ha).path rfl
      (hasDerivAt_const s a) (hasDerivAt_id' s)
    rw [iteratedDeriv_succ, ← funext ih, row_succ]
    simpa only [zero_smul,one_smul,zero_add] using hd.deriv.symm

variable {q : ℝ} {g : ℝ → ℝ}

theorem Box.joint (h : Box δ L (fun z => squeeze q z.1 g z.2)) (i j : ℕ) (ha : |a| < δ)
    (s : ℝ) : Pairing (Function.uncurry (jet q g i j)) (Function.uncurry (jet q g (i+1) j))
      (Function.uncurry (jet q g i (j+1))) (a,s) := by
  let F : Row := fun z => squeeze q z.1 g z.2
  have he (u v : ℕ) (a s) (ha : |a| < δ) :
      jet q g u v a s = price (row F u v) (a,s) := (h.entry ha u v s).symm
  have he' : Function.uncurry (jet q g i j) =ᶠ[𝓝 (a,s)] price (row F i j) := by
    have ht : ContinuousAt (fun p : Plane => |p.1|) (a,s) := by fun_prop
    filter_upwards [ht.eventually (gt_mem_nhds ha)] with z hz
    exact he i j _ _ hz
  have hh := (h.rows i j).tangent (p := (a,s)) ha
  have hm : price (axis (row F i j)) (a,s) = price (row F (i+1) j) (a,s) := by
    exact congrArg (fun f : ℝ → ℝ => transform f (Real.exp s)) (funext (h.advance ha i j))
  refine ⟨?_,?_,?_⟩
  · rw [he'.fderiv_eq]
    exact hh.tangent.congr_of_eventuallyEq he'
  · rw [he'.fderiv_eq,hh.left,hm]
    exact (he _ _ _ _ ha).symm
  · rw [he'.fderiv_eq,hh.right,← row_succ]
    exact (he _ _ _ _ ha).symm

end Squeeze

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson
