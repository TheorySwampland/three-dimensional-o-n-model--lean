module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Joint.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Price.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Word
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Read each magnetic insertion at its intrinsic scale, keeping the observation band a fixed small fraction of that scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer

open Critical Reference MeasureTheory Filter Finset Network.Flow
open QFTInfra.Foundation (Point)
open Critical.Interaction (Kernel UnitTwoPoint radius)
open Network.Diagram (radius_triangle radius_distance_comm)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Strong.Magnetic (info info_le info_mono)
open Letter.Packet.Field.Annulus (band within beyond pair)
open Chain.Scale.Report.Gain.Joining
open Meet.Marker (Second word)
open Meet.Calibration (enlarge)
open Product (Markov Spot Squares)
open scoped Topology Classical

variable {μ : FieldLaw 2} {δ C L B σ ℓ t D K₁ c : ℝ} {K : Kernel 2} {G : Reference.Source}
    {A I : Type} [Fintype A] {V : Reader (A × Tag.Bits)}
    {i j : I} {S : Finset I} {ψ : RealTest} {Q : FieldLaw 2}
    {w : I → Mark.Leg} {M N : ℕ} {v : Mark.Leg}
    {H : Field 2 → ℝ} {Z : ℕ → Field 2 → ℝ}
local notation "P₀" => μ.toMeasure

structure Sample (μ : FieldLaw 2) (V : Reader (A × Tag.Bits)) (δ ℓ : ℝ) (K : Kernel 2)
    (ψ : RealTest) : Prop where
  system : Spherical.Data μ K δ
  source : ∃ G : Reference.Source, Generates G μ
  unit : UnitTwoPoint K δ
  smooth : Spherical.Smooth K
  lower : 0 ≤ δ
  upper : δ ≤ 1
  positive : 0 < ℓ
  markov : Markov μ
  probe : ∃ Q : FieldLaw 2, Pack.Probe Q ψ
  estimate : ∃ σ > (0:ℝ), σ ≤ 1 ∧ ∃ L ≥ (0:ℝ), Close μ V δ ψ ℓ σ L
  prices : ∃ t D K₁ : ℝ, Squares μ V δ t D K₁

def width (c : ℝ) (v : Mark.Leg) := c * v.2.1.val

def disjoint (c : ℝ) (w : I → Mark.Leg) :=
  ∀ i j, i ≠ j → 16 * (width c (w i) + width c (w j)) ≤ radius ((w i).1 - (w j).1)

def ready (c : ℝ) (v : Mark.Leg) (M : ℕ) := 64*(zoom M).val ≤ width c v

theorem width_pos (hc : 0 < c) (v : Mark.Leg) : 0 < width c v :=
  mul_pos hc v.2.1.property

theorem ready_mono (h : ready c v M) (hn : M ≤ N) : ready c v N :=
  (mul_le_mul_of_nonneg_left (zoom_mono hn) (by norm_num : (0:ℝ) ≤ 64)).trans h

theorem fine (hc : 0 < c) (v : Mark.Leg) : ∀ᶠ n in atTop, ready c v n := by
  have h := (zoom_zero.const_mul (64:ℝ))
  exact h.eventually_le_const (by simpa only [mul_zero] using width_pos hc v)

def narrow (μ : FieldLaw 2) (V : Reader (A × Tag.Bits)) (δ ℓ c : ℝ)
    (v : Mark.Leg) (n : ℕ) :=
  point μ V δ ℓ v.2.1.val v.1 (zoom n) v.2.2 v.1 (width c v)

def ordinaryAt (ψ : RealTest) (δ : ℝ) (v : Mark.Leg) (k : ℕ) :=
  smooth ψ δ v.2.1.val v.1 (zoom k) v.2.2

def atSite (h : ready c v M) : Spot where
  x := v.1
  y := v.1
  r := zoom M
  R := width c v
  color := v.2.2
  large := h
  near := by
    rw [sub_self]
    simpa [radius] using (mul_nonneg (by norm_num : (0:ℝ) ≤ 64) (zoom_pos M).le).trans h

theorem narrow_eq (μ : FieldLaw 2) (V : Reader (A × Tag.Bits)) (δ ℓ t : ℝ)
    (hc : 0 < c) (h : ready c v M) :
    narrow μ V δ ℓ c v M = ((c⁻¹)^δ/ℓ) • (atSite h).read μ V δ t 0 := by
  have hr := (zoom M).property
  have hv := v.2.1.property
  rw [Spot.read,Spot.size_zero]
  change ((v.2.1.val/(zoom M).val)^δ / ℓ) • _ =
    _ • (((width c v/(zoom M).val)^δ) • shadow μ
      (motif V δ v.1 (zoom M) v.2.2) v.1 (width c v))
  rw [smul_smul]
  congr 1
  rw [div_mul_eq_mul_div,← Real.mul_rpow (inv_nonneg.mpr hc.le)
    (div_nonneg (width_pos hc v).le hr.le)]
  unfold width
  congr 2
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer
end
