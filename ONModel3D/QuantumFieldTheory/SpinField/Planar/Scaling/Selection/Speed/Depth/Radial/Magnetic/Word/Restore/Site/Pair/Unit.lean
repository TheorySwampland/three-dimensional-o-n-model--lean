module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Pair.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Pair.Ratio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The lattice displacement is the floor of the physical unit. This gives
a positive survey mass and a uniform bound for its reciprocal square root. -/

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

open Meet.Calibration (Ratio)
open Survey (axis)

theorem axis_round (hD : 0 < D) :
    |radius (embed 0 - embed (axis ⌊D⌋₊))-D| ≤ 1 := by
  have he : embed (0:Site) = 0 := by
    funext i
    change (((0:Site) i : ℤ) : ℝ) = 0
    simp
  have hm : radius (embed (axis ⌊D⌋₊)) = ⌊D⌋₊ := axis_length _
  rw [he,show radius (0-embed (axis ⌊D⌋₊)) = radius (embed (axis ⌊D⌋₊)-0) from
    radius_distance_comm ..,sub_zero,hm]
  exact abs_le.mpr ⟨by linarith only [Nat.lt_floor_add_one D],
    by linarith only [Nat.floor_le hD.le]⟩

include s hg in
theorem survey_ratio (hu : UnitTwoPoint K δ) (hψ : Pack.Probe Q ψ)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hC : 1 ≤ C) (hL : 0 ≤ L)
    (hσ : 0 < σ) (hσ' : σ ≤ 1) (hℓ : 0 < ℓ) (h : Close μ W δ ψ ℓ σ L)
    (ht : Meet.Restart.Tight W) (hm : Markov μ)
    (hR : 128 ≤ R) (h₀ : 4*R ≤ D) (hw : D ≤ C * R)
    (hs : pairBound C L * accuracy R σ ≤ 1/2) :
    Ratio (Real.sqrt (rawPair μ W δ ⌊D⌋₊))
      (ℓ / D^δ) (pairBound C L * accuracy R σ) :=
  pair_ratio s hg hu hψ hd hd' hC hL hσ hσ' hℓ h ht hm hR h₀ hw
    (axis_round (by linarith only [hR,h₀])) hs 0

theorem survey_inverse {u d : ℝ} (hD : 0 < D) (hℓ : 0 < ℓ)
    (h : Ratio (Real.sqrt u) (ℓ / D^δ) d) :
    0 < u ∧ (Real.sqrt u)⁻¹ ≤ (2/ℓ)*D^δ := by
  have hu := h.positive
  have hp := Real.rpow_pos_of_pos hD δ
  refine ⟨Real.sqrt_pos.mp hu,(inv_anti₀ (half_pos h.leading) h.lower).trans_eq ?_⟩
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
