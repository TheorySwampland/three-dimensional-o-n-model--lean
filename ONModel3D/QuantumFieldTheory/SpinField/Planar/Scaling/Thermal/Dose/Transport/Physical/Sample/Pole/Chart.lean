module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Reflection.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Mirror.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Sample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! After translating a future test by ten, reflect it and apply the
unit inversion. On the chart with the pole at minus one this gives
exactly the two sides of the transmitted planar Gram form. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Pole

open Critical
open QFTInfra.Foundation hiding radius
open Critical.Interaction (radius)
open Collision.Mirror (point point_apply reflect reflect_apply point_involutive reflect_involutive)
open Planar.Recovery.Layer.Match.Sphere.Reflection
  (axis chart half place_apply shifted_good kelvin_pole chart_kelvin radius_axis)
open Stress.Multiple.Expansion.Window (kelvin kelvin_acts placeTest placeTest_apply Valid)
open UniqueCFT.Kelvin (Good inv)
open Equator.Quiet.Level (swapPoint swapTest swapTest_support swapPoint_zero swapTest_compact)
open UniqueCFT (OrderedTest)
open UniqueCFT.GNS.Spectrum.Wick (shiftWord)

variable {Δ s t : ℝ} {f : RealTest} {n : ℕ}

def advance (s : ℝ) (f : RealTest) : RealTest :=
  SchwartzMap.compSubConstCLM ℝ (Pi.single 0 s) f

theorem advance_apply (s : ℝ) (f : RealTest) (x : QFTInfra.Foundation.Point 2) :
    advance s f x = f (x - Pi.single 0 s) := rfl

theorem advance_place (Δ s : ℝ) (f : RealTest) :
    placeTest Δ Planar.Recovery.Layer.Match.Sphere.Reflection.one (Pi.single 0 s) f =
      advance s f :=
  SchwartzMap.ext (fun x => place_apply Δ _ f x)

theorem advance_support (s : ℝ) (f : RealTest) (x : QFTInfra.Foundation.Point 2) :
    x ∈ tsupport ⇑(advance s f) ↔ x - Pi.single 0 s ∈ tsupport ⇑f := by
  change x ∈ tsupport (⇑f ∘ ⇑(Homeomorph.subRight (Pi.single 0 s))) ↔ _
  rw [tsupport_comp_eq_preimage]
  rfl

theorem advance_compact (s : ℝ) (hf : HasCompactSupport ⇑f) :
    HasCompactSupport ⇑(advance s f) :=
  hf.comp_homeomorph (Homeomorph.subRight (Pi.single 0 s))

theorem advance_add (s t : ℝ) (f : RealTest) :
    advance s (advance t f) = advance (s+t) f := by
  refine SchwartzMap.ext fun x => ?_
  rw [advance_apply,advance_apply,advance_apply,sub_sub,Pi.single_add]

theorem advance_reflect (s : ℝ) (f : RealTest) :
    advance s (reflect 0 f) = reflect 0 (advance (-s) f) := by
  refine SchwartzMap.ext fun x => ?_
  rw [advance_apply,reflect_apply,reflect_apply,advance_apply]
  apply congrArg f
  funext i
  by_cases hi : i = 0
  · subst i
    simp only [point_apply,ite_true,Pi.sub_apply,Pi.single_eq_same]
    ring
  simp [point_apply,hi]

def flip : QFTInfra.Foundation.Point 2 ≃ₜ QFTInfra.Foundation.Point 2 where
  toFun := Collision.Mirror.point 0
  invFun := Collision.Mirror.point 0
  left_inv := point_involutive _
  right_inv := point_involutive _
  continuous_toFun := by
    refine continuous_pi fun i => ?_
    simp only [point_apply]
    split <;> fun_prop
  continuous_invFun := by
    refine continuous_pi fun i => ?_
    simp only [point_apply]
    split <;> fun_prop

theorem reflect_support (f : RealTest) : tsupport ⇑(reflect 0 f) = Collision.Mirror.point 0 ⁻¹' tsupport ⇑f :=
  tsupport_comp_eq_preimage ⇑f flip

theorem reflect_compact (hf : HasCompactSupport ⇑f) : HasCompactSupport ⇑(reflect 0 f) :=
  hf.comp_homeomorph flip

theorem reflect_good (hf : Good f) : Good (reflect 0 f) := by
  have hz : Collision.Mirror.point 0 0 = 0 := by funext i; simp [point_apply]
  refine ⟨reflect_compact hf.1,?_⟩
  rw [reflect_support,Set.mem_preimage,hz]
  exact hf.2

open QFTInfra.WightmanAxiom

theorem word_advance (hs : 0 ≤ s) (u : OrderedTest n) (i : Fin n) :
    swapTest ((shiftWord hs u).f i) = advance s (swapTest (u.f i)) := by
  refine SchwartzMap.ext fun x => ?_
  change u.f i (swapPoint x - timeShiftVec 2 s) =
    u.f i (swapPoint (x - Pi.single 0 s))
  rw [map_sub swapPoint,Equator.Quiet.Level.swapPoint_time]

private theorem flip_radius (x : QFTInfra.Foundation.Point 2) : radius (Collision.Mirror.point 0 x) = radius x := by
  rw [radius,radius]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i = 0 <;> simp [point_apply,hi]

private theorem flip_inv (x : QFTInfra.Foundation.Point 2) : inv (Collision.Mirror.point 0 x) = Collision.Mirror.point 0 (inv x) := by
  funext i
  rw [Planar.Recovery.Layer.Match.Sphere.Reflection.inv_apply,flip_radius,point_apply,
    point_apply,Planar.Recovery.Layer.Match.Sphere.Reflection.inv_apply]
  by_cases hi : i = 0 <;> simp [hi]

theorem reflected_kelvin (Δ : ℝ) (hf : Good f) :
    kelvin Δ (reflect 0 f) = reflect 0 (kelvin Δ f) := by
  refine SchwartzMap.ext fun x => ?_
  rw [kelvin_acts Δ _ (reflect_good hf),reflect_apply,reflect_apply,kelvin_acts Δ _ hf]
  change radius x ^ (2*Δ-6) * f (Collision.Mirror.point 0 (inv x)) =
    radius (Collision.Mirror.point 0 x) ^ (2*Δ-6) * f (inv (Collision.Mirror.point 0 x))
  rw [flip_inv,flip_radius]

def outside (f : RealTest) : RealTest := reflect 0 (advance 10 f)

def inside (Δ : ℝ) (f : RealTest) : RealTest := kelvin Δ (outside f)

def facing (Δ : ℝ) (f : RealTest) : RealTest := kelvin Δ (advance 9 f)

def transfer (Δ : ℝ) (f : RealTest) : RealTest := kelvin Δ (advance 1 f)

theorem transfer_outside (Δ : ℝ) (hf : Good (advance 9 f)) :
    transfer Δ (outside f) = reflect 0 (facing Δ f) := by
  rw [transfer,outside,advance_reflect,advance_add,show -(1:ℝ)+10=9 by norm_num,
    reflected_kelvin Δ hf]
  rfl

private theorem chart_eq (Δ : ℝ) (f : RealTest) :
    chart Δ f = advance (-(1/2)) (transfer Δ f) := by
  have hh : -half = Pi.single 0 (-(1/2)) := by
    funext i
    by_cases hi : i = 0 <;> simp [half,axis,hi]
  rw [chart,hh,advance_place,axis,advance_place]
  rfl

theorem transfer_inside (Δ : ℝ) (hf : Good (advance 9 f))
    (ho : Good (outside f)) (hp : -axis ∉ tsupport ⇑(outside f)) :
    transfer Δ (inside Δ f) = advance 1 (facing Δ f) := by
  have he := chart_kelvin (Δ := Δ) ho hp
  rw [chart_eq,chart_eq,transfer_outside Δ hf,advance_reflect,
    reflect_involutive 0 _,neg_neg] at he
  have hh := congrArg (advance (1/2)) he
  rw [advance_add,advance_add,add_neg_cancel,add_halves] at hh
  have h₀ (g : RealTest) : advance 0 g = g := by
    refine SchwartzMap.ext fun x => ?_
    rw [advance_apply,Pi.single_zero,sub_zero]
  rw [h₀] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Pole
end
