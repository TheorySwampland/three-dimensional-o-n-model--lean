module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Plane.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Heated
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Module
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! The opposite generator at a translated time is an exact
quadratic in the displacement. Its linear coefficient determines
the dilation generator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Plane

open Filter Set
open UniqueCFT.Geometry.Wedge (Motion Flow)
open scoped Topology ContDiff

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : ℝ → Motion H} {V : Motion H} {l : Flow (Motion H)}
    {x y : H} {s t a b : ℝ}

open Radial (energy)
open Real (log)

private theorem delta (f : Parameter → H) (hf : DifferentiableAt ℝ f 0) (a b : ℝ) :
    fderiv ℝ f 0 (a,b,1) =
      a • deriv (fun t => f (t,0,0)) 0 + b • deriv (fun t => f (0,t,0)) 0 +
        deriv (fun t => f (0,0,t)) 0 := by
  have h₁ : HasDerivAt (fun t : ℝ => (t,(0:ℝ),(0:ℝ))) ((1,0,0) : Parameter) 0 :=
    (hasDerivAt_id' _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_const _ _))
  have h₂ : HasDerivAt (fun t : ℝ => ((0:ℝ),t,(0:ℝ))) ((0,1,0) : Parameter) 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  have h₃ : HasDerivAt (fun t : ℝ => ((0:ℝ),(0:ℝ),t)) ((0,0,1) : Parameter) 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
  have he (g : ℝ → Parameter) (z : Parameter) (hg : HasDerivAt g z 0) (hz : g 0 = 0) :
      deriv (fun t => f (g t)) 0 = fderiv ℝ f 0 z := by
    have hu : HasFDerivAt f (fderiv ℝ f 0) (g 0) := hz.symm ▸ hf.hasFDerivAt
    exact (hu.comp_hasDerivAt 0 hg).deriv
  rw [he _ _ h₁ rfl,he _ _ h₂ rfl,he _ _ h₃ rfl,← map_smul,← map_smul,← map_add,← map_add]
  simp

private def shift (t k : ℝ) : Parameter :=
  (t/(1-k*t)-t,-2*log (1-k*t),k/(1-k*t))

private theorem shifted_derivative (t : ℝ) :
    HasDerivAt (shift t) (t^2,2*t,1) 0 := by
  have hd : HasDerivAt (fun k : ℝ => 1-k*t) (-t) 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const t).const_sub 1
  have hn : 1-(0:ℝ)*t ≠ 0 := by simp
  have h₁ := ((hasDerivAt_const (0:ℝ) t).fun_div hd hn).sub_const t
  have h₂ := (hd.log hn).const_mul (-2)
  have h₃ := (hasDerivAt_id' (0:ℝ)).fun_div hd hn
  exact (h₁.congr_deriv (show _ = t^2 by ring)).prodMk
    ((h₂.congr_deriv (show _ = 2*t by simp)).prodMk
      (h₃.congr_deriv (show _ = 1 by simp)))

theorem Relations.conjugate_energy (h : Relations U V l)
    (hx : DifferentiableAt ℝ (path U V l x) 0) (t : ℝ) :
    U (-t) (energy (opposite U V) (U t x)) = energy (opposite U V) x +
      (-2 * Complex.I * t) • deriv (fun s => l s x) 0 + t^2 • energy U x := by
  have hz : shift t 0 = 0 := by simp [shift]
  have hm : HasFDerivAt (path U V l x) (fderiv ℝ (path U V l x) 0) (shift t 0) := by
    rw [hz]
    exact hx.hasFDerivAt
  have hd := hm.comp_hasDerivAt 0 (shifted_derivative t)
  have he : HasDerivAt (fun k => opposite U V k (U t x))
      (U t (fderiv ℝ (path U V l x) 0 (t^2,2*t,1))) 0 := by
    refine ((U t).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
      |>.hasFDerivAt.comp_hasDerivAt 0 hd).congr_of_eventuallyEq ?_
    have hc : Continuous (fun k : ℝ => 1-k*t) := by fun_prop
    filter_upwards [(hc.tendsto 0).eventually_const_lt (show 0 < 1-0*t by simp)] with k hk
    change (opposite U V k * U t) x = (U t * transport U V l (shift t k)) x
    rw [h.exchange hk,transport,shift]
    dsimp only
    rw [← mul_assoc,← mul_assoc,← h.group.add,add_sub_cancel]
  rw [energy,he.deriv,map_smul,show ∀ v, U (-t) (U t v) = v from fun v => by
    change (U (-t) * U t) v = _
    rw [← h.group.add,neg_add_cancel,h.group.zero]
    rfl,delta _ hx]
  simp only [path_eq,h.axis_time,h.axis_scale,h.axis_other,energy,← Complex.coe_smul,
    Complex.ofReal_mul,Complex.ofReal_ofNat]
  module

open Radial (Strong moved smooth near)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (conjugate mem_conjugate)
open Real (log exp)

variable [CompleteSpace H] {G : Ground H} {r R : ℝ} {A B : H →L[ℂ] H}

namespace Annular

theorem joint (hA : Annular G U V l r b A) (h : Region G U V l) :
    Joint G U V l (max r b) A := by
  have hm (a : ℝ) (ha : a ≤ max r b) :
      G.net.alg (near a) ≤ G.net.alg (near (max r b)) :=
    G.net.mono fun _ hx => lt_of_lt_of_le hx ha
  exact ⟨Radial.smooth_mono (hm _ (le_max_left ..)) (hA.direct h),
    Radial.smooth_mono (hm _ (le_max_right ..)) (hA.inverse h),hA.chart h⟩

theorem conjugate_energy (hA : Annular G U V l r b A) (h : Region G U V l) (t : ℝ) :
    U (-t) (energy (opposite U V) (U t (A G.vacuum))) =
      energy (opposite U V) (A G.vacuum) +
      (-2 * Complex.I * t) • deriv (fun s => l s (A G.vacuum)) 0 +
      t^2 • energy U (A G.vacuum) :=
  h.toRelations.conjugate_energy (((hA.joint h).vector h).differentiableAt (by simp)) t

theorem derivative_energy (hA : Annular G U V l r b A) (h : Region G U V l) :
    HasDerivAt (fun t => U (-t) (energy (opposite U V) (U t (A G.vacuum))))
      ((-2 * Complex.I) • deriv (fun s => l s (A G.vacuum)) 0) 0 := by
  let y := deriv (fun s => l s (A G.vacuum)) 0
  let z := energy U (A G.vacuum)
  have h₁ := (hasDerivAt_id' (0:ℝ)).smul_const ((-2 * Complex.I) • y)
  have h₂ := ((hasDerivAt_id' (0:ℝ)).pow 2).smul_const z
  have h₃ := ((h₁.const_add (energy (opposite U V) (A G.vacuum))).add h₂)
  refine (h₃.congr_deriv (by simp [y])).congr_of_eventuallyEq (.of_forall fun t => ?_)
  simpa only [mul_smul (-2 * Complex.I),Complex.coe_smul,smul_comm (-2 * Complex.I) t]
    using! hA.conjugate_energy h t

end Annular

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Plane
end
