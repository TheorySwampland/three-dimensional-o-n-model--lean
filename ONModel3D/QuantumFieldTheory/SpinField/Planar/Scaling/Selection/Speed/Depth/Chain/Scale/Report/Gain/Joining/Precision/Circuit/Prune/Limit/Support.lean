module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Limit.Second
import Mathlib.Tactic.Linarith

/-! Every other leg, whether still on the bounded observation or already replaced by a smooth window, is exterior to the active one. -/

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

theorem disjoint.apart (h : disjoint c w) (hc : 0 < c) (hij : i ≠ j) :
    width c (w i) + width c (w j) ≤ radius ((w i).1 - (w j).1) :=
  (le_mul_of_one_le_left (add_nonneg (width_pos hc _).le (width_pos hc _).le)
    (by norm_num : (1:ℝ) ≤ 16)).trans (h i j hij)

theorem narrow_band (μ : FieldLaw 2) (V : Reader (A × Tag.Bits)) (δ ℓ c : ℝ)
    (v : Mark.Leg) (n : ℕ) :
    Measurable[info (band v.1 (width c v))] (narrow μ V δ ℓ c v n) :=
  measurable_const.mul stronglyMeasurable_condExp.measurable

theorem tests_inside (hψ : Pack.Probe Q ψ) (hM : ∀ i, ready c (w i) M)
    (δ : ℝ) (i : I) (m : ℕ) :
    Measurable[info (within (w i).1 (width c (w i)))] (tests ψ δ w M i m) := by
  have h := ready_mono (hM i) (Nat.le_add_right M m)
  exact local_smooth hψ h (atSite h).near _ _ _

variable [Fintype I] [DecidableEq I]

theorem tests_away (hψ : Pack.Probe Q ψ) (hM : ∀ i, ready c (w i) M)
    (hc : 0 < c) (hw : disjoint c w) (δ : ℝ) (t : I → ℕ) (i : I) (S : Finset I) :
    Measurable[info (beyond (w i).1 (width c (w i)))]
      (fixed (tests ψ δ w M) (insert i S) t) := by
  let _ : MeasurableSpace (Field 2) := info (beyond (w i).1 (width c (w i)))
  refine Finset.measurable_prod _ fun j hj => ?_
  have hi : j ≠ i := fun e => (mem_sdiff.mp hj).2 (mem_insert.mpr (.inl e))
  exact (tests_inside hψ hM δ j (t j)).mono
    (info_mono (disjoint_exterior (hw.apart hc hi)).1) le_rfl

omit [Fintype I] [DecidableEq I] in
theorem reading_away (μ : FieldLaw 2) (V : Reader (A × Tag.Bits)) (δ ℓ : ℝ)
    (hc : 0 < c) (hw : disjoint c w) (M n : ℕ) (hi : i ∉ S) :
    Measurable[info (beyond (w i).1 (width c (w i)))]
      (moving (reading μ V δ ℓ c w M) S n) := by
  let _ : MeasurableSpace (Field 2) := info (beyond (w i).1 (width c (w i)))
  refine Finset.measurable_prod _ fun j hj => ?_
  have hi' : j ≠ i := fun e => hi (e ▸ hj)
  exact (narrow_band μ V δ ℓ c (w j) (M+n)).mono
    (info_mono (disjoint_exterior (hw.apart hc hi')).2) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer
end
