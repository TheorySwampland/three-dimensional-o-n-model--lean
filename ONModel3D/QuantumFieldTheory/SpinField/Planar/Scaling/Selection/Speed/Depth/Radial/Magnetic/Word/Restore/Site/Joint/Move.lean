module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Joint.Window
import Mathlib.Tactic.Linarith

/-! Use the same simultaneous stopping estimate for a moving subword and
for that subword with its next bounded leg attached. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData

open Critical Reference MeasureTheory Filter Finset
open QFTInfra.Foundation (Point Config)
open Critical.Interaction (Kernel UnitTwoPoint radius)
open Network.Diagram (radius_triangle radius_distance_comm)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Strong.Magnetic (info info_le info_mono)
open Letter.Packet.Field.Annulus (band within beyond pair)
open Chain.Scale.Report.Gain.Joining
open Meet.Marker (Second word mix)
open Meet.Calibration (normalized enlarge)
open Product (Markov Placement physical)
open scoped Topology Classical

variable {μ : FieldLaw 2} {δ C L B σ ℓ : ℝ} {K : Kernel 2} {G : Reference.Source}
    {A I : Type} [Fintype A] [Fintype I] [DecidableEq I] {W : Reader (A × Tag.Bits)}
    {m g : ℕ} {a : I → Signal.Mark} {z : I → Point 2} {D u : I → ℝ}
    {i j : I} {S : Finset I} {ψ : RealTest} {Q : FieldLaw 2}

variable (s : Spherical.Data μ K δ) (hg : Reference.Generates G μ)
    (h : Placement m g a z unit)

theorem moving_second (hu : Product.Priced μ W δ ℓ m g C B)
    (hp : ∀ r : Spacing, r.val ≤ 1 → Placement m g a z r)
    (hD : ∀ i, 0 < D i ∧ D i ≤ C * scale m g (a i))
    (hh : ∀ i, (Real.sqrt (u i))⁻¹ ≤ C*(D i)^δ) (S : Finset I) (n : ℕ) :
    Second μ.toMeasure (moving (bounded μ W δ ℓ m g a z D) S n) (Real.exp (B * Product.cost m g a)) := by
  have hs := hu a z D u (zoom n) (hp _ (zoom_small n)) hD hh ∅ S
  rw [show word S (mix ∅ (normalized u (surface μ W m g ∘ a))
    (physical μ W δ ℓ m g a z D (zoom n))) = word S (physical μ W δ ℓ m g a z D (zoom n)) from
    funext (Meet.Marker.mixed_empty _ _ _)] at hs
  exact hs

theorem moving_pair (hu : Product.Priced μ W δ ℓ m g C B)
    (hp : ∀ r : Spacing, r.val ≤ 1 → Placement m g a z r)
    (hD : ∀ i, 0 < D i ∧ D i ≤ C * scale m g (a i))
    (hh : ∀ i, (Real.sqrt (u i))⁻¹ ≤ C*(D i)^δ)
    (hi : i ∉ S) (n : ℕ) :
    Second μ.toMeasure (bounded μ W δ ℓ m g a z D i n *
      moving (bounded μ W δ ℓ m g a z D) S n) (Real.exp (B * Product.cost m g a)) := by
  rw [← moving_insert _ hi n]
  exact moving_second hu hp hD hh _ _

omit [Fintype I] [DecidableEq I] in
include s hg h in
theorem point_accuracy (hu : UnitTwoPoint K δ) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hψ : Pack.Probe Q ψ) (hD : ∀ i, 0 < D i ∧ D i ≤ C * scale m g (a i))
    (hC : 1 ≤ C) (hc : Close μ W δ ψ ℓ σ L) (hL : 0 ≤ L)
    (hσ : 0 < σ) (hσ' : σ ≤ 1) (i : I) (k n : ℕ) (hn : k ≤ n) :
    Second μ.toMeasure (bounded μ W δ ℓ m g a z D i n -
      shadow μ (ordinary ψ δ a z D i k) (center (a i)) (scale m g (a i)))
        ((C*L+2560*C)*(zoom k).val^σ) := by
  have hr : 64*(zoom k).val ≤ scale m g (a i) :=
    (mul_le_of_le_one_right (by norm_num) (zoom_small k)).trans (h.large i)
  have he := point_window s hg hu hd hd' hψ (zoom_mono hn) hr (center_near h i)
    (hD i).1 hC (hD i).2 (a i).2.2 hc hL hσ hσ'
  have ht : 1 ≤ scale m g (a i) := (by norm_num : (1:ℝ) ≤ 64).trans (h.large i)
  have hp := zoom_pos k
  have he₀ := zero_le_one.trans hC
  have hs := zero_le_one.trans ht
  exact enlarge he (by positivity) (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (div_nonneg hp.le hs) (div_le_self hp.le ht) hσ.le) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
