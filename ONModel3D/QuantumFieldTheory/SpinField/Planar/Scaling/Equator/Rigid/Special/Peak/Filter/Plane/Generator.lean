module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Plane.Prepared
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Heated
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Moving the opposite generator through a positive heat produces
the dilation term and the quadratic time correction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Plane

open Filter Set
open UniqueCFT.Geometry.Wedge (Motion Flow)
open scoped Topology ContDiff

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : ℝ → Motion H} {V : Motion H} {l : Flow (Motion H)}
    {x y : H} {s t a b : ℝ}

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Thermal.Dose.Transport.Physical (Heats)
open Radial (Clock energy orbit)
open Real (exp log)

variable {J : Conjugation H} {p : ℝ → H →L[ℂ] H}

def translated (U : ℝ → Motion H) (V : Motion H) (l : Flow (Motion H)) (a : ℝ) (x : H) :=
  energy (opposite U V) x + (2*a) • deriv (fun s => l s x) 0 - a^2 • energy U x

namespace Tempered

private theorem scale_product {f : ℝ → ℝ} {z : ℝ → H} (h : Relations U V l)
    (hf : HasDerivAt f s 0) (hf₀ : f 0 = 0) (hz : HasDerivAt z y 0) (hz₀ : z 0 = x)
    (hx : DifferentiableAt ℝ (fun t => l t x) 0) :
    HasDerivAt (fun t => l (f t) (z t)) (s • deriv (fun t => l t x) 0 + y) 0 := by
  let L (t : ℝ) := (l (f t)).toLinearIsometry.toContinuousLinearMap
  have hb : ∀ᶠ t in 𝓝 (0:ℝ), ‖L t‖ ≤ 1 := .of_forall fun t =>
    (L t).opNorm_le_bound zero_le_one fun v => by rw [one_mul]; exact ((l _).norm_map v).le
  have hd : HasDerivAt (fun t => L t (z 0)) (s • deriv (fun t => l t x) 0) 0 := by
    rw [hz₀]
    exact hx.hasDerivAt.scomp_of_eq 0 hf hf₀.symm
  have hc : ContinuousAt (fun t => L t y) 0 :=
    ((h.scaling y).continuousAt.comp (f := f) hf.continuousAt)
  have he : L 0 y = y := by change l (f 0) y = y; rw [hf₀,l.zero]; rfl
  have hh := Radial.product hb hd hc hz
  rw [he] at hh
  exact hh

private theorem heat_product {f : ℝ → ℝ} {z : ℝ → H} (hc : Clock U p)
    (ha : 0 < a) (hf : HasDerivAt f s 0) (hf₀ : f 0 = a) (hz : HasDerivAt z y 0)
    (hz₀ : z 0 = x) (hx : x ∈ orbit U) :
    HasDerivAt (fun t => p (f t) (z t)) (s • (-p a (energy U x)) + p a y) 0 := by
  have hp : 0 < f 0 := hf₀.symm ▸ ha
  have hb : ∀ᶠ t in 𝓝 (0:ℝ), ‖p (f t)‖ ≤ 1 :=
    (hf.continuousAt.eventually (lt_mem_nhds hp)).mono fun _ ht => hc.contract _ (le_of_lt ht)
  have hd : HasDerivAt (fun t => p (f t) (z 0)) (s • (-p a (energy U x))) 0 := by
    rw [hz₀]
    exact (hc.derivative _ ha x hx).scomp_of_eq 0 hf hf₀.symm
  have hh := Radial.product (A := fun t => p (f t)) hb hd
    ((Radial.Passage.heat_derivative hc hp y).continuousAt.comp hf.continuousAt) hz
  rwa [hf₀] at hh

theorem generator (h : Tempered U V l J p) (ha : 0 < a)
    (hx : x ∈ orbit U) (hl : DifferentiableAt ℝ (fun t => l t x) 0)
    (hq : ∃ b > (0:ℝ), ∃ y, x = J.push (p b) y) :
    HasDerivWithinAt (fun t => J.push (p t) (p a x))
      (-(p a (translated U V l a x))) (Ici 0) 0 := by
  obtain ⟨b,hb,y,hy⟩ := hq
  let d (t : ℝ) := 1+a*t
  let u (t : ℝ) := a/d t
  let v (t : ℝ) := -log (d t) + -log (d t)
  let w (t : ℝ) := t/d t + b
  have hd : HasDerivAt d a 0 := by
    simpa only [mul_one] using ((hasDerivAt_id' (0:ℝ)).const_mul a).const_add 1
  have hd₀ : d 0 = 1 := by simp [d]
  have hn : d 0 ≠ 0 := by rw [hd₀]; norm_num
  have hu : HasDerivAt u (-(a^2)) 0 := by
    refine ((hasDerivAt_const (0:ℝ) a).fun_div hd hn).congr_deriv ?_
    rw [hd₀]
    ring
  have hv : HasDerivAt v (-(2*a)) 0 := by
    refine ((hd.log hn).neg.add (hd.log hn).neg).congr_deriv ?_
    rw [hd₀]
    ring
  have hw : HasDerivAt w 1 0 := by
    refine (((hasDerivAt_id' (0:ℝ)).fun_div hd hn).add_const b).congr_deriv ?_
    rw [hd₀]
    ring
  have hw₀ : w 0 = b := by simp [w]
  have hz := (h.derivative hb y).scomp_of_eq 0 hw hw₀.symm
  rw [one_smul,← hy] at hz
  have hs := scale_product h.rel hv (by simp [v,hd₀]) hz
    (show J.push (p (w 0)) y = x by rw [hw₀,hy]) hl
  have hp := heat_product h.clock ha hu (by simp [u,hd₀]) hs
    (by change l (v 0) (J.push (p (w 0)) y) = x; rw [hw₀,hy,show v 0 = 0 by simp [v,hd₀],l.zero]; rfl) hx
  refine (hp.congr_deriv ?_).hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ self_mem_Ici
  · simp only [translated,map_add,map_sub,map_neg,ContinuousLinearMap.map_smul_of_tower]
    module
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht₀ : 0 ≤ t := ht
  change J.push (p t) (p a x) = p (u t) (l (v t) (J.push (p (w t)) y))
  rw [Radial.Contour.exchange h.heat ha.le ht₀,hy,
    h.heat.push_add (by positivity) hb.le,Heats.dilate_add]

end Tempered

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Plane
end
