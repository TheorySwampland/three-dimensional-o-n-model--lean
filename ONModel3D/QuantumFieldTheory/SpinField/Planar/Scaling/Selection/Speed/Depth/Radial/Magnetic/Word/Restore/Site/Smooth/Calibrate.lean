module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Smooth.Read
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Normalize with the actual probe mass at each scale. Under one view the
normalized magnetic windows cluster around the same radial vector. -/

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

def smooth (ψ : RealTest) (δ D : ℝ) (x : Point 2) (r : Spacing) (i : Fin 2) : Field 2 → ℝ :=
  ((D/r.val)^δ / probeMass ψ) • spin (placeTest δ r x ψ) i

def pulled (δ : ℝ) (ψ : RealTest) (p : Pivot c y w R) (x : Point 2) (r : Spacing) :=
  unitTest δ p.sphere (offset c w) (placeTest δ r x ψ)

def reference (K : Kernel 2) (δ : ℝ) (ψ : RealTest) (p : Pivot c y w R)
    (x : Point 2) (r : Spacing) (i : Fin 2) : Hall K δ :=
  ((R/r.val)^δ / probeMass ψ) • radial K δ (singleton (pulled δ ψ p x r) i)

theorem smooth_view (hψ : Pack.Probe Q ψ) (hx : radius (x-c) ≤ w)
    (hr : r.val ≤ w) (i : Fin 2) :
    View s hg p (smooth ψ δ R x r i) (reference K δ ψ p x r i) := by
  have h := view_spin s hg p (p.target hψ hx hr δ) i
  rw [place_unit] at h
  exact h.smul _

theorem pulled_mass (hψ : Pack.Probe Q ψ) (δ : ℝ) (x : Point 2) (r : Spacing) :
    ((R/r.val)^δ / probeMass ψ) * probeMass (pulled δ ψ p x r) = 4^δ := by
  have hr := Real.rpow_pos_of_pos r.property δ
  have ha := Real.rpow_pos_of_pos p.sphere.property δ
  have hp := probeMass_pos hψ
  have hm := probeMass_place (pulled δ ψ p x r) δ (offset c w) p.sphere
  unfold pulled at hm
  rw [place_unit,probeMass_place] at hm
  have he : probeMass (pulled δ ψ p x r) = r.val^δ * probeMass ψ / p.sphere.val^δ :=
    (eq_div_iff ha.ne').mpr ((mul_comm _ _).trans hm.symm)
  rw [he,Real.div_rpow p.large.le r.property.le]
  have h₀ : R^δ = (4:ℝ)^δ * p.sphere.val^δ := by
    rw [← Real.mul_rpow (by norm_num) p.sphere.property.le,
      show 4*p.sphere.val = R from by change 4*(R/4)=R; ring]
  rw [h₀]
  field_simp

include s in
theorem reference_near (hu : UnitTwoPoint K δ) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hψ : Pack.Probe Q ψ) (hx : radius (x-c) ≤ w) (hr : r.val ≤ w)
    (hX : Good X) (hX' : radius (X 0) ≤ 20*w/R) (i : Fin 2) :
    ‖reference K δ ψ p x r i - (4:ℝ)^δ • stateAt K δ i X‖ ≤ 64 * (20*w/R) := by
  have hm := pulled_mass p hψ δ x r
  have h := window_error s hu hd hd' (p.target hψ hx hr δ) hX hX' i
  let a := (R/r.val)^δ / probeMass ψ
  have ha : 0 < a := div_pos (Real.rpow_pos_of_pos (div_pos p.large r.property) _)
    (probeMass_pos hψ)
  unfold reference
  rw [← hm,mul_smul,← smul_sub,norm_smul,Real.norm_of_nonneg ha.le]
  refine (mul_le_mul_of_nonneg_left h ha.le).trans ?_
  change a * (probeMass (pulled δ ψ p x r) * _) ≤ _
  rw [← mul_assoc,show a * probeMass (pulled δ ψ p x r) = 4^δ from hm]
  have hb : (4:ℝ)^δ ≤ 4 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 4) hd'
  have hp : 0 < 20*w/R := div_pos (mul_pos (by norm_num) p.positive) p.large
  exact (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ 16*(20*w/R))).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
