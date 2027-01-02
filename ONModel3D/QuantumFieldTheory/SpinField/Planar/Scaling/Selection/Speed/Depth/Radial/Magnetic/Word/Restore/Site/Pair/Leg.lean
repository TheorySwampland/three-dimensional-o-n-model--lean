module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Pair.Unit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Use the strict pair normalization on the rounded unit-scale reader, and
move the smooth comparison to the exact requested point. -/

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
variable {u : ℝ}

include s hg in
theorem leg_difference (hu : UnitTwoPoint K δ) (hψ : Pack.Probe Q ψ)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hC : 1 ≤ C) (hL : 0 ≤ L)
    (hσ : 0 < σ) (hσ' : σ ≤ 1) (h : Close μ W δ ψ ℓ σ L)
    (hR : 128 ≤ R) (hD : 0 < D) (hw : D ≤ C * R)
    (ht : Ratio (Real.sqrt u) (ℓ / D^δ) (pairBound C L * accuracy R σ))
    (hx : radius (x-y) ≤ 2) (hr : r.val ≤ 1) (i : Fin 2) :
    Second μ.toMeasure ((Real.sqrt u)⁻¹ • shadow μ (motif W δ y unit i) y R -
      point μ W δ ℓ D x r i y R) (loss C L * accuracy R σ) := by
  have h₀ : 0 < R := by linarith only [hR]
  have hb := leg_nonneg hC hL
  have ha : 0 ≤ accuracy R σ := by unfold accuracy; positivity
  have hn := mul_nonneg hb ha
  have hv := point_rounded s hg hu hd hd' hψ hr hR hx hD hC hw i h hL hσ hσ'
  have hf := h.leg hd hd' hC hL hσ hR hD hw y i
  have hp := test_bound s hg hu hψ hd hd' hC hL hR hD hw y i
  have he := ht.change hb hn hn hp hf (second_reverse hv hn)
  exact enlarge he (by have := pair_nonneg C L; positivity) (by unfold loss; exact le_of_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
