module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Pair.Conditional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Power.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration.Leg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Use one scale, one accuracy and one constant for both reference legs,
the rounded readout and the exact magnetic point. -/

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

def legBound (C L : ℝ) := C*L+2560*C
def pairBound (C L : ℝ) := 3*(legBound C L)^2+192
def loss (C L : ℝ) := 2*legBound C L + 2*pairBound C L * legBound C L + legBound C L
def accuracy (R σ : ℝ) := (2/R)^σ

theorem leg_bound (hC : 1 ≤ C) (hL : 0 ≤ L) : C*52 ≤ legBound C L ∧ C*L ≤ legBound C L := by
  unfold legBound
  constructor <;> linarith only [hC,mul_nonneg (zero_le_one.trans hC) hL]

theorem leg_nonneg (hC : 1 ≤ C) (hL : 0 ≤ L) : 0 ≤ legBound C L :=
  (mul_nonneg (zero_le_one.trans hC) hL).trans (leg_bound hC hL).2

theorem pair_nonneg (C L : ℝ) : 0 ≤ pairBound C L := by unfold pairBound; positivity

theorem loss_nonneg (hC : 1 ≤ C) (hL : 0 ≤ L) : 0 ≤ loss C L := by
  have ht := leg_nonneg hC hL
  have hp := pair_nonneg C L
  unfold loss
  positivity

theorem accuracy_range (hR : 128 ≤ R) (hσ : 0 < σ) (hσ' : σ ≤ 1) :
    2/R ≤ accuracy R σ ∧ accuracy R σ ≤ 1 :=
  power_small hσ hσ' (by norm_num) (by linarith only [hR])

theorem unit_normalized (μ : FieldLaw 2) (W : Reader (A × Tag.Bits)) (δ ℓ D : ℝ)
    (x : Point 2) (i : Fin 2) (R : ℝ) :
    (ℓ / D^δ)⁻¹ • shadow μ (motif W δ x unit i) x R =
      point μ W δ ℓ D x unit i x R := by
  rw [point,inv_div]
  simp [unit]

include s hg in
theorem test_bound (hu : UnitTwoPoint K δ) (hψ : Pack.Probe Q ψ)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hC : 1 ≤ C) (hL : 0 ≤ L)
    (hR : 128 ≤ R) (hD : 0 < D) (hw : D ≤ C * R) (x : Point 2) (i : Fin 2) :
    Second μ.toMeasure (shadow μ (smooth ψ δ D x unit i) x R) (legBound C L) := by
  exact enlarge (smooth_scaled s hg hu hd hd' hψ (same_near x (by linarith only [hR]))
    (by norm_num [unit]; linarith only [hR]) hD hC hw i)
    (mul_nonneg (zero_le_one.trans hC) (by norm_num)) (leg_bound hC hL).1

theorem Close.leg (h : Close μ W δ ψ ℓ σ L)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hC : 1 ≤ C) (hL : 0 ≤ L) (hσ : 0 < σ)
    (hR : 128 ≤ R) (hD : 0 < D) (hw : D ≤ C * R) (x : Point 2) (i : Fin 2) :
    Second μ.toMeasure ((ℓ / D^δ)⁻¹ • shadow μ (motif W δ x unit i) x R -
      shadow μ (smooth ψ δ D x unit i) x R) (legBound C L * accuracy R σ) := by
  have h₀ : 0 < R := by linarith only [hR]
  have h₁ : 0 ≤ C := zero_le_one.trans hC
  have hl : 64*unit.val ≤ R := by norm_num [unit]; linarith only [hR]
  rw [unit_normalized]
  refine enlarge (h.scaled hL hd hd' hD hC hw hl (same_near x h₀) i) ?_ ?_
  · exact mul_nonneg (mul_nonneg h₁ hL) (Real.rpow_nonneg (div_nonneg unit.property.le h₀.le) _)
  exact mul_le_mul (leg_bound hC hL).2
    (Real.rpow_le_rpow (div_nonneg unit.property.le h₀.le)
      (div_le_div_of_nonneg_right (by norm_num [unit] : unit.val ≤ 2) h₀.le) hσ.le)
      (Real.rpow_nonneg (div_nonneg unit.property.le h₀.le) _) (leg_nonneg hC hL)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
