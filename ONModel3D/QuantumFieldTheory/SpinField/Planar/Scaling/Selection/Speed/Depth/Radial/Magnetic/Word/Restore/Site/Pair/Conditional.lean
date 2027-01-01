module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Power.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Band
import Mathlib.Tactic.Linarith

/-! On disjoint balls, both actual tags and smooth field probes have the
same two-point integral as their annular projections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData

open Critical Reference MeasureTheory Filter
open QFTInfra.Foundation (Point)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Strong.Magnetic (info info_le)
open Letter.Packet.Field.Annulus (band within beyond)
open Letter.Packet.Field.Plane.Vertex (affine)
open Chain.Scale.Report.Gain.Joining
open Meet.Marker (Second)
open Meet.Calibration (square_eq second_of_norm)
open scoped Topology Classical

variable {μ : FieldLaw 2} {δ C : ℝ}
    {x y : Point 2} {r : Spacing} {R : ℝ}
    {f g : Field 2 → ℝ}

open Critical.Interaction (Kernel radius)
open Spherical Spherical.Cell
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Letter.Packet.Field (Inside Near FiniteReadout)
open Letter.Packet.Sensor (Approaches)

variable {K : Kernel 2} {G : Reference.Source}
    {A : Type} [Fintype A] {U W : Reader (A × Tag.Bits)} {ψ : RealTest} {i : Fin 2}
    {p c a b lo hi : ℝ} {ρ : Group3 →* Equiv.Perm A}
    (s : Data μ K δ) (hg : Reference.Generates G μ)

open Stress.Multiple.Expansion.Window (placeTest)
open Meet.Calibration (add multiply enlarge)

variable {Q : FieldLaw 2} {D σ ℓ L B : ℝ}

open Critical.Interaction (UnitTwoPoint)
open Recovery.Strong.Magnetic (info_mono)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Network.Diagram (radius_triangle radius_distance_comm)
open Product (Markov)
open Letter.Packet.Field.Annulus (pair)
variable {x' y' : Point 2} {R' : ℝ}

theorem disjoint_exterior (hd : R+R' ≤ radius (y-y')) :
    within y R ⊆ beyond y' R' ∧ band y R ⊆ beyond y' R' := by
  have ha (z : Point 2) (h : radius (z-y) ≤ R) : R' ≤ radius (z-y') := by
    linarith! only [h,hd,radius_triangle y z y',radius_distance_comm z y]
  constructor
  · intro z hz
    have hh : radius (z-y) ≤ R/2 := hz
    exact ha _ (by linarith only [hh,show 0 ≤ radius (z-y) from Real.sqrt_nonneg _])
  exact fun z hz => ha z hz.2.le

theorem pair_projected (h : Markov μ) (hR : 0 < R) (hR' : 0 < R')
    (hd : R+R' ≤ radius (y-y')) (hf : MemLp f 2 μ.toMeasure) (hg : MemLp g 2 μ.toMeasure)
    (h₁ : Measurable[info (within y R)] f) (h₂ : Measurable[info (within y' R')] g) :
    (∫ ω, shadow μ f y R ω * shadow μ g y' R' ω ∂μ.toMeasure) =
      ∫ ω, f ω * g ω ∂μ.toMeasure := by
  have hd' : R'+R ≤ radius (y'-y) := by
    rw [add_comm,show radius (y'-y) = radius (y-y') from radius_distance_comm ..]
    exact hd
  have ha := pair (h y R hR) h₁
    (shadow_measurable.mono (info_mono (disjoint_exterior hd').2) le_rfl) hf (shadow_mem hg)
  have hb := pair (h y' R' hR') h₂ (h₁.mono (info_mono (disjoint_exterior hd).1) le_rfl) hg hf
  refine ha.trans ((integral_congr_ae (.of_forall fun _ => mul_comm ..)).trans ?_)
  exact hb.trans (integral_congr_ae (.of_forall fun _ => mul_comm ..))

theorem nearby_support (hr : 64*r.val ≤ R) (hy : 8*radius (x-y) ≤ R) :
    within x (2*r.val) ⊆ within y R := by
  intro z hz
  have hh : radius (z-x) ≤ 2*r.val/2 := hz
  change radius (z-y) ≤ R/2
  linarith! only [hh,hy,hr,radius_triangle z x y,show 0 < r.val from r.property]

theorem local_smooth (hψ : Pack.Probe Q ψ) (hr : 64*r.val ≤ R)
    (hy : 8*radius (x-y) ≤ R) (δ D : ℝ) (i : Fin 2) :
    Measurable[info (within y R)] (smooth ψ δ D x r i) := by
  have he : Measurable[info (within y R)] (spin (placeTest δ r x ψ) i) := by
    refine Spherical.Cell.local_record (X := spinRow (placeTest δ r x ψ) i)
      (fun _ => Stress.Multiple.Expansion.Window.placeTest_compact δ r x hψ.compact) ?_
    intro j z hz
    exact nearby_support hr hy (show z ∈ within x (2*r.val) from by
      change radius (z-x) ≤ 2*r.val/2
      linarith! only [probe_support hψ δ (x := x) (r := r) (z := z) hz])
  exact measurable_const.smul he

theorem same_near (y : Point 2) (hR : 0 < R) : 8*radius (y-y) ≤ R := by
  simpa [Critical.Interaction.radius] using hR.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
