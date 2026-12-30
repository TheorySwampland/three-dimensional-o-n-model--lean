module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Pole.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window.Regular
import Mathlib.Tactic.Linarith
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Path.Sample
import Mathlib.Tactic.Ring

/-! The charted ordered test windows are mutually disjoint and strictly
inside the punctured sphere. The outward affine motion of the original
planar probe induces radial contraction on their vectors. -/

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

structure Forward (f : RealTest) : Prop where
  compact : HasCompactSupport ⇑f
  positive : ∀ y ∈ tsupport ⇑f, 0 < y 0

theorem unshift {x : QFTInfra.Foundation.Point 2} (hx : x ∈ tsupport ⇑(outside f)) :
    Collision.Mirror.point 0 x - Pi.single 0 10 ∈ tsupport ⇑f := by
  rwa [outside,reflect_support,Set.mem_preimage,advance_support] at hx

namespace Forward

variable (h : Forward f)
include h

theorem translated {x : QFTInfra.Foundation.Point 2} (hx : x ∈ tsupport ⇑(advance t f)) :
    t < x 0 := by
  have hp := h.positive _ ((advance_support ..).mp hx)
  rw [Pi.sub_apply,Pi.single_eq_same] at hp
  exact sub_pos.mp hp

theorem far {x : QFTInfra.Foundation.Point 2} (hx : x ∈ tsupport ⇑(outside f)) :
    1 < radius x := by
  have hp := h.positive _ (unshift hx)
  rw [Pi.sub_apply,Pi.single_eq_same,point_apply,ite_eq_left rfl] at hp
  have h₀ : 1 < |x 0| := lt_abs.mpr (.inr (by linarith))
  exact h₀.trans_le ((Real.norm_eq_abs _).symm.le.trans
    ((norm_le_pi_norm x 0).trans (Collision.norm_le_radius _)))

theorem avoids : -axis ∉ tsupport ⇑(outside f) := fun h' => (h.far h').ne' radius_axis

theorem before : Good (outside f) :=
  ⟨reflect_compact (advance_compact _ h.compact),fun h' => by
    have hp := h.positive _ (unshift h')
    norm_num [point_apply] at hp⟩

theorem after : Good (advance 9 f) :=
  ⟨advance_compact _ h.compact,fun h' => by
    have hp := h.translated h'
    norm_num at hp⟩

theorem front (Δ : ℝ) : Forward (facing Δ f) := by
  refine ⟨((kelvin_acts Δ).good h.after).1,?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := (kelvin_acts Δ).support h.after hx
  rw [Planar.Recovery.Layer.Match.Sphere.Reflection.inv_apply]
  exact mul_pos (inv_pos.mpr
    (Planar.Recovery.Layer.Match.Sphere.Reflection.radius_sq_pos (h.after.nonzero hy)))
    (lt_trans (by norm_num) (h.translated hy))

theorem incoming (Δ : ℝ) : Good (inside Δ f) := (kelvin_acts Δ).good h.before

theorem interior {x : QFTInfra.Foundation.Point 2} (hx : x ∈ tsupport ⇑(inside Δ f)) :
    x ≠ 0 ∧ radius x < 1 := by
  refine ⟨(h.incoming Δ).nonzero hx,?_⟩
  obtain ⟨y,hy,rfl⟩ := (kelvin_acts Δ).support h.before hx
  have hf := h.far hy
  rw [show radius (inv y) = (radius y)⁻¹ from UniqueCFT.Kelvin.radius_inv (h.before.nonzero hy)]
  exact inv_lt_one_of_one_lt₀ hf

end Forward

def source (u : OrderedTest n) (i : Fin n) := swapTest (u.f i)

theorem forward (u : OrderedTest n) (i : Fin n) : Forward (source u i) := by
  refine ⟨swapTest_compact (u.compact i),fun y hy => ?_⟩
  rw [source,swapTest_support,Set.mem_preimage] at hy
  exact (u.positive i _ hy).trans_eq (swapPoint_zero y)

def image (Δ : ℝ) (u : OrderedTest n) := inside Δ ∘ source u

theorem valid (Δ : ℝ) (u : OrderedTest n) : Valid (image Δ u) := by
  refine ⟨fun i => ((forward u i).incoming Δ).1,fun i _ hx =>
    (forward u i).interior (Δ := Δ) hx,?_⟩
  intro i j hij
  refine Set.disjoint_left.mpr ?_
  intro x hx hy
  obtain ⟨y,hy',rfl⟩ := (kelvin_acts Δ).support (forward u i).before hx
  obtain ⟨z,hz,he⟩ := (kelvin_acts Δ).support (forward u j).before hy
  obtain rfl := UniqueCFT.Kelvin.inv_bijective.injective he
  have h₁ := unshift hy'
  have h₂ := unshift hz
  rw [source,swapTest_support,Set.mem_preimage] at h₁ h₂
  rcases lt_or_gt_of_ne hij with h|h
  · exact lt_irrefl _ (u.ordered i j h _ h₁ _ h₂)
  exact lt_irrefl _ (u.ordered j i h _ h₂ _ h₁)

open Equator.Quiet.Level.Disk (stretch stretch_apply)
open Equator.Quiet.Level.Disk.Chart (dilate)
open Equator.Quiet.Level.Disk.Path (swap_stretch)
open Planar.Recovery.Layer.Match.Sphere (kelvin_scale rev)
open Stress.Multiple.Expansion.Window (placed_window)
open Stress.Insertion.Radial (flow BoundedOrbit)
open QFTInfra.CFT

def move (Δ : ℝ) (r : Spacing) (hr : r.val ≤ 1) (u : OrderedTest n) :=
  dilate Δ (inv_pos.mpr r.property)
    (shiftWord (show 0 ≤ 10-10*r.val by linarith) u)

private theorem reverse_place (Δ : ℝ) (r : Spacing) (f : RealTest) :
    reflect 0 (placeTest Δ r 0 f) = placeTest Δ r 0 (reflect 0 f) := by
  refine SchwartzMap.ext fun x => ?_
  rw [reflect_apply,placeTest_apply,placeTest_apply,sub_zero,sub_zero,reflect_apply]
  congr 2
  change r.val⁻¹ • Collision.Mirror.point 0 x = Collision.Mirror.point 0 (r.val⁻¹ • x)
  funext i
  by_cases hi : i = 0 <;> simp [point_apply,hi]

theorem outside_move (Δ : ℝ) (r : Spacing) (hr : r.val ≤ 1)
    (u : OrderedTest n) (i : Fin n) :
    outside (source (move Δ r hr u) i) = placeTest Δ (rev r) 0 (outside (source u i)) := by
  simp only [source,outside,move,dilate,swap_stretch,word_advance,← reverse_place]
  refine congrArg (reflect 0) (SchwartzMap.ext fun x => ?_)
  rw [advance_apply,stretch_apply,advance_apply,placeTest_apply,sub_zero,advance_apply]
  have hh : (Scaling.Dilation.space (rev r)).symm x = (r.val⁻¹)⁻¹ • x := rfl
  rw [hh,show (rev r).val = r.val⁻¹ from rfl,inv_inv,Real.inv_rpow r.property.le,smul_sub,sub_sub]
  have he : r.val • (Pi.single 0 10 : QFTInfra.Foundation.Point 2) + Pi.single 0 (10-10*r.val) = Pi.single 0 10 := by
    funext j
    by_cases hj : j = 0
    · simp only [hj,Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul]
      ring
    simp [hj]
  rw [he]

theorem image_move (Δ : ℝ) (r : Spacing) (hr : r.val ≤ 1) (u : OrderedTest n) :
    image Δ (move Δ r hr u) = placeTest Δ r 0 ∘ image Δ u := by
  funext i
  simp only [image,Function.comp_apply,inside,outside_move,kelvin_scale Δ _ (forward u i).before,
    show rev (rev r) = r from Subtype.ext (inv_inv _)]

theorem step {G : ScalarStressKernel 2 (Fin 2)}
    (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (r : Spacing) (hr : r.val ≤ 1) (l : Fin n → Fin 2) (u : OrderedTest n) :
    flow G Δ r.val (Stress.Multiple.Expansion.Window.window G Δ l (image Δ u)) = Stress.Multiple.Expansion.Window.window G Δ l (image Δ (move Δ r hr u)) := by
  rw [image_move,placed_window hc hb hr l (valid Δ u)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Pole
end
