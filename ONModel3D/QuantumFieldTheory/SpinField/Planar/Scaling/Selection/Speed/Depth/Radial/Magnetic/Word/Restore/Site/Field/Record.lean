module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Field.Statement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Field.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Pair.Leg
import Mathlib.Tactic.Linarith

/-! On the original survey list, identify the actual pair, its positive root
and the rounded-to-exact error for every finite point approximation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData

open Critical Reference MeasureTheory Filter Finset
open Recovery.Letter Recovery.Layer.Match
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Chain.Scale.Report.Gain.Joining
open Survey (Index referenceMass shell thickness)
open Network.Flow (Frame)
open Network.Flow.Mark (Book)
open Contact (marks stationaryPoint)
open Meet.Marker (word rest Second)
open Meet.Calibration (normalized)
open scoped Classical Topology

variable {A κ : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype κ] [DecidableEq κ]
    {F : Frame κ} {b : Book κ}
    {m g : ℕ} {ψ : RealTest} {p σ L lo hi ε : ℝ}

open Product (Markov physical)
open Critical.Interaction (Kernel UnitTwoPoint)
open Meet.Calibration (Ratio)
open QFTInfra.Foundation (Point)
variable {μ Q : FieldLaw 2} {W : Reader (A × Tag.Bits)} {k : Kernel 2}
    {G : Reference.Source} {δ ℓ c ρ C B : ℝ} {j : ℕ} {z : List Signal.Mark}
    {x : Index z → Point 2} {d : Index z → ℝ}
    (s : Spherical.Data μ k δ) (hg : Reference.Generates G μ)
    (K : Channel (width m) (A × Tag.Bits))

include s hg in
theorem field_record (hu : UnitTwoPoint k δ) (hψ : Pack.Probe Q ψ)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hC : 1 ≤ C) (hL : 0 ≤ L)
    (hσ : 0 < σ) (hσ' : σ ≤ 1) (hℓ : 0 < ℓ) (he : 2/ℓ ≤ C)
    (h : Close μ W δ ψ ℓ σ L) (ht : Meet.Restart.Tight W) (hm : Markov μ)
    (hv : LayoutData m g j σ L C c ρ z x d) (i : Index z) :
    let u := referenceMass (K := K) (g := g) (H := thickness 4 j) Tag.mark z (W.sensor.draw μ)
    let v := normalized u (surface μ W m g ∘ z.get)
    0 < u i ∧ (Real.sqrt (u i))⁻¹ ≤ C*(d i)^δ ∧
      (Real.sqrt (u i))⁻¹ ≤ Real.exp (ρ*j) ∧ ∀ n,
      Second μ.toMeasure (v i - physical μ W δ ℓ m g z.get x d (zoom n) i)
        (loss C L * Real.exp (-c*j)) := by
  intro u v
  have hR := hv.range i
  have hn : 0 < (z.get i).2.1 := by
    rw [hv.floor]
    exact Nat.floor_pos.mpr (by linarith only [hR.low,hR.large])
  have hr : Ratio (Real.sqrt (u i)) (ℓ / (d i)^δ)
      (pairBound C L * accuracy (scale m g (z.get i)) σ) := by
    unfold u
    rw [observed_pair μ W δ K g _ _ _ hn,hv.floor]
    exact survey_ratio s hg hu hψ hd hd' hC hL hσ hσ' hℓ h ht hm hR.large
      hR.low hR.high hR.small
  obtain ⟨h₀,h₁⟩ := survey_inverse hR.positive hℓ hr
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hR.positive.le _))
  refine ⟨h₀,h₂,h₂.trans (hR.inverse δ hd'),fun n => ?_⟩
  have h₃ := leg_difference s hg hu hψ hd hd' hC hL hσ hσ' h hR.large hR.positive hR.high hr
    ((hv.placed unit le_rfl).rounded i) (zoom_small n) (z.get i).2.2
  rw [motif_unit] at h₃
  exact Meet.Calibration.enlarge h₃
    (mul_nonneg (loss_nonneg hC hL)
      ((div_nonneg (by norm_num) (show 0 ≤ scale m g (z.get i) from by
        linarith only [hR.large])).trans (accuracy_range hR.large hσ hσ').1))
    (mul_le_mul_of_nonneg_left hR.precise (loss_nonneg hC hL))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
