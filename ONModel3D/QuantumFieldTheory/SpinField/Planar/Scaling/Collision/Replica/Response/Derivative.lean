module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Scan
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add

/-! A smooth weight on the common angle and the unexposed Cartesian
coordinate does not change the propagation rule. The product rule
contributes an extra term only in the second coordinate. The angular
integration cancels that entire derivative. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response

open MeasureTheory NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Endpoint.Fold (law first second disk_deriv)
open Endpoint.Fold.Step (Triple insert dx dy terms move pair insert_cont dx_cont dy_cont
  insert_deriv dx_terms integral_terms)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E) {P : Test I}

omit [Fintype I] in
theorem terms_mul (p : XY.Charge I) (l : List I) (a : I) (F : XY.Charge I → List I → ℝ)
    (c : ℝ) :
    terms g p l a F * c = terms g p l a (fun q m => F q m * c) := by
  rw [terms,terms,add_mul,Finset.sum_mul,mul_assoc (l.count a : ℝ)]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun e _ => ?_)
  unfold pair move
  ring

private theorem scan_origin (hP : Smooth P) (r : I → ℝ) (p : XY.Charge I)
    (a : I) (l : List I) :
    HasDerivAt (fun s : ℝ => scan g P (r + s • Pi.single a 1) p (a::l))
      (r a * terms g p l a (scan g P r)) 0 := by
  obtain ⟨D,hD,hd⟩ := hP.2 a
  have hc : Continuous fun z : Triple I => P z.1 z.2.2 :=
    hP.1.comp (continuous_fst.prodMk continuous_snd.snd)
  have hc' : Continuous fun z : Triple I => D z.1 z.2.2 :=
    hD.comp (continuous_fst.prodMk continuous_snd.snd)
  let F := fun u x y => insert g 1 0 p l u x y * P u y
  let X := fun u x y => dx g 1 0 p l a u x y * P u y
  let Y := fun u x y => dy g 1 0 p l a u x y * P u y + insert g 1 0 p l u x y * D u y
  have h := disk_deriv r a F X Y ((insert_cont g 1 0 p l).mul hc)
    ((dx_cont g 1 0 p l a).mul hc)
    (((dy_cont g 1 0 p l a).mul hc).add ((insert_cont g 1 0 p l).mul hc'))
    (fun u x y α β v w hα hβ ha hb => by
      refine ((insert_deriv a g 1 0 p l u x y α β v w hα hβ ha hb).mul
        (hd u y β w hβ hb)).congr_deriv ?_
      simp only [hα,hβ,zero_smul,add_zero,X,Y]
      ring)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  · refine congrArg (r a * ·) ?_
    simp only [X,dx_terms,terms_mul]
    exact integral_terms g p l a (fun q m z =>
      insert g 1 0 q m z.1 (first r z) (second r z) * P z.1 (second r z))
      (fun q m => integrable_scan g hP.1 r q m)
  · refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [F,Endpoint.Fold.Step.insert,Endpoint.Fold.word,List.map_cons,List.prod_cons]
    ring

/-- Radial derivative at the value of an updated coordinate. -/
theorem scan_deriv (hP : Smooth P) (r : I → ℝ) (p : XY.Charge I)
    (a : I) (l : List I) (t : ℝ) :
    HasDerivAt (fun s => scan g P (Function.update r a s) p (a::l))
      (t * terms g p l a (scan g P (Function.update r a t))) t := by
  have h := (scan_origin g hP (Function.update r a t) p a l).comp_of_eq t
    ((hasDerivAt_id' t).sub_const t) (sub_self t).symm
  have he (s : ℝ) : Function.update r a t + (s-t) • Pi.single a (1:ℝ) =
      Function.update r a s := by
    funext i
    by_cases hi : i = a <;> simp [hi]
  simpa only [Function.comp_def,he,Function.update_self,mul_one] using h

theorem propagates (hP : Smooth P) : Propagates g (scan g P) where
  bounded l := by
    obtain ⟨C,hC,h⟩ := scan_bounded g hP.1
    exact ⟨C,hC,fun r h₀ h₁ p => (abs_le.mp (h r h₀ h₁ p l)).1⟩
  zero := scan_zero g P
  growth r p a l t := ⟨_,scan_deriv g hP r p a l t,fun _ _ => le_rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response
