module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Smooth.Calibrate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Radial.Second
import Mathlib.Tactic.Linarith

/-! Uniform annular second moments for normalized probes and the difference
between any two windows that fit the same shifted ball. -/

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

open Recovery.Strong.Magnetic (info)
open Shear.Net.Window (Atom placed radial interior_of_valid)
open Spherical (Inner Outer outward inward)
open Spherical.Cell (spin spinRow spin_square)
open Meet.Marker (Second)
variable {G : Reference.Source} {f g : Field 2 → ℝ} {u v : Hall K δ}
    (hg : Reference.Generates G μ) (p : Pivot c y w R)

variable {r' : Spacing} {x' : Point 2}

include s hg in
theorem smooth_bound (hu : UnitTwoPoint K δ) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hψ : Pack.Probe Q ψ) (hx : 8*radius (x-y) ≤ R) (hr : 64*r.val ≤ R) (i : Fin 2) :
    Second μ.toMeasure (shadow μ (smooth ψ δ R x r i) y R) 52 := by
  let q : Pivot x y r.val R := ⟨r.property,hr,hx⟩
  have hn : radius (x-x) ≤ r.val := by
    simpa [QFTInfra.Foundation.radius] using (show 0 ≤ r.val from r.property.le)
  have hl : 0 < 20*r.val/R := div_pos (mul_pos (by norm_num) r.property) q.large
  obtain ⟨X,hX,hX'⟩ := axis_point hl q.bound
  refine (smooth_view s hg q hψ hn le_rfl i).second ?_
  have hi := reference_near s q hu hd hd' hψ hn le_rfl hX hX' i
  have hh := state_norm s hu hd hd' hX q.bound hX' i
  have hb : (4:ℝ)^δ ≤ 4 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 4) hd'
  have ha : ‖(4:ℝ)^δ • stateAt K δ i X‖ ≤ 4*5 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (4:ℝ)^δ)]
    exact mul_le_mul hb hh (norm_nonneg _) (by norm_num)
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add hi ha).trans ?_)
  linarith only [q.bound]

include s hg p in
theorem smooth_difference (hu : UnitTwoPoint K δ) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hψ : Pack.Probe Q ψ) (hx : radius (x-c) ≤ w) (hr : r.val ≤ w)
    (hx' : radius (x'-c) ≤ w) (hr' : r'.val ≤ w) (i : Fin 2) :
    Second μ.toMeasure (shadow μ (smooth ψ δ R x r i) y R -
      shadow μ (smooth ψ δ R x' r' i) y R) (128*(20*w/R)) := by
  have hl : 0 < 20*w/R := div_pos (mul_pos (by norm_num) p.positive) p.large
  obtain ⟨X,hX,hX'⟩ := axis_point hl p.bound
  have hi := reference_near s p hu hd hd' hψ hx hr hX hX' i
  have hj := reference_near s p hu hd hd' hψ hx' hr' hX hX' i
  have h := smooth_view s hg p hψ hx hr i
  have h' := smooth_view s hg p hψ hx' hr' i
  refine second_ae ((h.sub h').second ?_) (shadow_sub h.1 h'.1)
  rw [norm_sub_rev] at hj
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hi hj).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
