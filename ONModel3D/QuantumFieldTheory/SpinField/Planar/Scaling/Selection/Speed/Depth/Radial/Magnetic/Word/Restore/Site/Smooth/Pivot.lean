module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Smooth.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Radial.Placement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Magnetic
import Mathlib.Tactic.Linarith

/-! Pick one punctured ball for a family of windows of diameter at most the
common scale. Their annular tests are separated from the whole ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData

open Critical Reference MeasureTheory Filter Stress
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry (interaction_radius radius_smul radius_pos)
open Critical.Interaction (Kernel UnitTwoPoint)
open Insertion.Radial (state Good inv_radius axisTime radius_axisTime)
open Chain.Scale.Report.Gain.Joining
open Spherical (Hall Data)
open Network.Diagram (radius_triangle radius_distance_comm)
open scoped RealInnerProductSpace Topology Classical

variable {μ : FieldLaw 2} {K : Kernel 2} {δ L : ℝ} {i : Fin 2}
    {x y : Point 2} {X Y : Config 2 1} (s : Data μ K δ)

open Recovery.Layer.Match
open Multiple.Expansion.Window (Valid placeTest placeTest_apply placeTest_support placeTest_compact window)
open Shear.Net.Window (mass)
variable {ψ φ : RealTest} {Q : FieldLaw 2} {r : Spacing}

open Letter.Packet.Field.Annulus (band)
open Shear.Net.Window (unitTest unit_apply unit_compact unit_support place_unit)
variable {c z : Point 2} {w R : ℝ}

structure Pivot (c y : Point 2) (w R : ℝ) : Prop where
  positive : 0 < w
  small : 64*w ≤ R
  near : 8*radius (c-y) ≤ R

def offset (c : Point 2) (w : ℝ) := c - (3*w) • axisTime

theorem offset_dist (c : Point 2) (hw : 0 ≤ w) :
    radius (c-offset c w) = 3*w := by
  rw [offset,sub_sub_cancel,radius_smul (by positivity : 0 ≤ 3*w),radius_axisTime,mul_one]

theorem probe_radius (hψ : Pack.Probe Q ψ) (hz : z ∈ tsupport ⇑ψ) :
    radius z ≤ 1 := by
  have h : ‖z‖ ≤ 1/2 := (Sphere.magnetic_cell hψ).norm () hz
  linarith! only [h,Collision.Ring.radius_le_two_norm z]

theorem probe_support (hψ : Pack.Probe Q ψ) (δ : ℝ) {z : Point 2}
    (hz : z ∈ tsupport ⇑(placeTest δ r x ψ)) : radius (z-x) ≤ r.val := by
  obtain ⟨v,hv,rfl⟩ := placeTest_support δ r x hψ.compact hz
  rw [add_sub_cancel_right,radius_smul r.property.le]
  exact mul_le_of_le_one_right r.property.le (probe_radius hψ hv)

namespace Pivot

variable (p : Pivot c y w R)

include p in
theorem large : 0 < R := (mul_pos (by norm_num) p.positive).trans_le p.small

def sphere (p : Pivot c y w R) : Spacing := ⟨R/4,div_pos p.large (by norm_num)⟩

theorem outer : ∀ z ∈ band y R, p.sphere.val < radius (z-offset c w) := by
  intro z hz
  change R/4 < _
  linarith! only [p.positive,p.small,p.near,hz.1,radius_triangle z (offset c w) c,
    radius_triangle z c y,radius_distance_comm c (offset c w),offset_dist c p.positive.le]

include p in
theorem bound : 20*w/R ≤ 1/2 := by
  rw [div_le_iff₀ p.large]
  linarith only [p.small,p.positive]

theorem target (hψ : Pack.Probe Q ψ) (hx : radius (x-c) ≤ w) (hr : r.val ≤ w) (δ : ℝ) :
    Concentrated (unitTest δ p.sphere (offset c w) (placeTest δ r x ψ)) (20*w/R) := by
  refine ⟨fun z => ?_,unit_compact _ _ _ (placeTest_compact δ r x hψ.compact),p.bound,?_⟩
  · rw [unit_apply]
    exact mul_nonneg (inv_nonneg.mpr (Real.rpow_nonneg p.sphere.property.le _))
      (nonneg_place hψ.nonneg _ _ _ _)
  intro z hz
  let v := p.sphere.val • z + offset c w
  have hv : radius (v-x) ≤ r.val := probe_support hψ δ (unit_support _ _ _ _ hz)
  have hb : radius (v-offset c w) = R/4 * radius z := by
    unfold v
    rw [add_sub_cancel_right,radius_smul p.sphere.property.le]
    rfl
  have hu := radius_triangle v x c
  have ha := offset_dist c p.positive.le
  constructor
  · intro he
    have hv' : v = offset c w := by simp [v,he]
    rw [hv'] at hu hv
    linarith only [ha,hv,hr,hx,hu,radius_distance_comm c (offset c w),p.positive]
  rw [le_div_iff₀ p.large]
  linarith only [ha,hv,hr,hx,hu,radius_triangle v c (offset c w),hb]

end Pivot

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
