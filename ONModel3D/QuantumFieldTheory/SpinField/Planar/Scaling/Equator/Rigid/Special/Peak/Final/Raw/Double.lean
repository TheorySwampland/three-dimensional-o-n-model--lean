module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Assembly
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Freeze the reference law on twice the angular patch. This
gives a full unit ball of parameter values around every point
at which the ramp estimate takes derivatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame cut)
open Source.Motion
open scoped Topology

variable {t s u h B C A : ℝ} {x y z p : Point 2}

open scoped ContDiff

namespace Tile

def double (P : Tile) : Tile := { P with side := 2 * P.side }

variable {P : Tile} {v : Point 2}

theorem single (h : Patch P.double B) : Patch P B := by
  have hp : 0 < 2*P.side := h.positive
  have hs : 1000*(2*P.side) ≤ ‖P.center‖ := h.small
  have hv : 1000*(2*P.side)*P.speed ≤ B := h.size
  refine ⟨h.curve,h.time,h.sensor,by linarith only [hp],
    by linarith only [hs,hp],h.rate,?_,h.scale,h.narrow⟩
  linarith only [hv,h.unit]

theorem half_source (P : Tile) (x : Point 2) :
    P.double.source ((1/2:ℝ) • x) = P.source x := by
  simp only [source,double,smul_smul]
  rw [show 2*P.side*(1/2) = P.side by ring]

theorem half_norm (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖(1/2:ℝ) • (x+y)‖ ≤ 1 := by
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  linarith only [norm_add_le x y,hx,hy]

def family (P : Tile) (x v y : Point 2) :=
  lengthLog P.t P.s (P.source (x+v)) P.u y

theorem family_smooth (hs : 0 < P.s) (x : Point 2) :
    ContDiff ℝ ∞ (Function.uncurry (P.family x)) := by
  let f (v : Point 2 × Point 2) := (x+v.1,v.2)
  have hh : ContDiff ℝ ∞ f := (contDiff_const.add contDiff_fst).prodMk contDiff_snd
  have ht := (length_regular P hs).comp hh
  exact ht

theorem family_shape (e : Patch P.double B)
    (hs : B = Source.Gate.scale P.t P.s P.u P.center)
    (hx : ‖x‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    Final.Moment.Shape B (Source.Gate.width P.s) (Profile.span P.s) P.originAt
      (P.family x v) := by
  have hh := Profile.shape e (half_norm hx hv) hs
  rw [half_source] at hh
  exact hh

theorem family_derivative (hs : 0 < P.s) (x y v : Point 2) (j : ℕ) :
    iteratedFDeriv ℝ j (fun z => P.family x z y) v =
      (1/2:ℝ)^j • iteratedFDeriv ℝ j
        (Profile.field P.t P.s P.u P.double.side P.center y) ((1/2:ℝ) • (x+v)) := by
  let f := Profile.field P.t P.s P.u P.double.side P.center y
  have ht : ContDiff ℝ ∞ f := by
    have hh : ContDiff ℝ ∞ (fun v : Point 2 => (v,y)) := contDiff_id.prodMk contDiff_const
    have hc := (length_regular P.double hs).comp hh
    exact hc
  have he : (fun z => P.family x z y) = fun z => f ((1/2:ℝ) • (x+z)) := by
    funext z
    unfold family
    rw [← half_source]
    rfl
  rw [he,iteratedFDeriv_comp_add_left (f := fun z => f ((1/2:ℝ) • z)),
    iteratedFDeriv_comp_const_smul _ (contDiff_infty.mp ht j)]

end Tile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end
