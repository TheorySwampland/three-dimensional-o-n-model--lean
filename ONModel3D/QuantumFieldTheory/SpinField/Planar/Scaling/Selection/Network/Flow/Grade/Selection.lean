module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Configure
import Mathlib.Tactic.Positivity

/-! Select the inner words before the dilation, preserving the preimages of both averages. Large powers of any prescribed integer period give the required price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open Critical NonGaussian Filter MeasureTheory
open Eliminate (Label low realize averaged)
open Equator.Rigid (normalizedKernel Measured)
open Letter.Packet.Field.Annulus.Symmetry (fixed sector fixedEigen)
open Mobius.Table (Outside)
open Mobius.Table.Power.Annular (kit)
open Coordinate (synth read dual)
open ContinuousLinearMap (adjoint)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High (realize_frames)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Height (Lift control)

variable {Q : FieldLaw 2} {Δ A P a b : ℝ} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ P)] {r β j : ℕ}

open Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High (room surplus)
open Letter.Packet.Field.Annulus.Symmetry (sector_finite)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {f : RealTest}

omit [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem explicit_lift (s : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ P))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hQ : Q ∈ clusterLaws ν S f) (ha : 0 < a) (hab : a < b) (hb : b < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : κ → Label a b →₀ ℝ, Lift e s (averaged s.system s.orthogonal e c) ε := by
  obtain ⟨c,hc,he⟩ := Eliminate.rows e (Network.Template.dense_of_cluster hν hS hf hQ s.system
    ha hab hb) hε
  exact ⟨c,Eliminate.averaged_project s.system s.orthogonal e hc,
    Eliminate.averaged_near s.system s.orthogonal e he,Eliminate.realize_turn s.system s.orthogonal e c⟩

variable {m : ℕ} {D : ℝ}
local notation "cutoff" => (((m+2)*2:ℕ):ℝ)

set_option maxHeartbeats 1400000 in
theorem selection (s : Spectrum Q Δ) [FiniteDimensional ℝ (low Q Δ cutoff)]
    (e : OrthonormalBasis κ ℝ (low Q Δ cutoff))
    (u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal cutoff))
    (y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hw : Measured ν S f) (hQ : Q ∈ clusterLaws ν S f) (hA : 4096 ≤ A)
    (ha : 0 < a) (hab : a < b) (hb : b ≤ Mobius.Table.unit/2)
    (hβ : 1 < β) (hm : 20 ≤ m) (hD : 3 ≤ D) (hd : D < (m:ℝ)) :
    ∃ c : κ → Label a b →₀ ℝ, ∀ᶠ j : ℕ in atTop,
      ∃ d : κ → Outside →₀ ℝ, Nonempty (Template s e u y a b A β j c d
        (((β:ℝ)^j)^D / ((β:ℝ)^j)^3)) := by
  obtain ⟨c,hc⟩ := explicit_lift s e hν hS hf hQ ha hab
    (hb.trans_lt (by unfold Mobius.Table.unit; norm_num)) one_pos
  have h₀ := Mobius.Table.Power.weights_annular e hm hν hS hf hw hQ s.system hb hc.project hc.near
  have ht := tendsto_pow_atTop_atTop_of_one_lt hβ
  have hu := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  have hP : 3 < cutoff := hD.trans_lt (hd.trans_le
    (by exact_mod_cast (show m ≤ (m+2)*2 by omega)))
  refine ⟨c,?_⟩
  filter_upwards [ht.eventually h₀,hu.eventually (surplus hd),hu.eventually (room hP),
    hu.eventually_gt_atTop (A^2),eventually_gt_atTop 0] with j h hs hr hB hj
  let L := ((β^j : ℕ):ℝ)
  have hβ' : 1 < (β:ℝ) := by exact_mod_cast hβ
  have hl : 1 < L := by simpa only [L,Nat.cast_pow] using one_lt_pow₀ hβ' hj.ne'
  have hpos := one_pos.trans hl
  have hε : 0 < min ((1:ℝ)/8) (L^cutoff)⁻¹ :=
    lt_min (by norm_num) (inv_pos.mpr (Real.rpow_pos_of_pos hpos _))
  obtain ⟨d,hd'⟩ := explicit_lift s e hν hS hf hQ
    (show (0:ℝ) < 1/4 by norm_num) (show (1:ℝ)/4 < 1/2 by norm_num) (by norm_num) hε
  have hnear := hd'.near.trans (min_le_right _ _)
  rw [Real.rpow_natCast] at hnear
  obtain ⟨C,hC,hw'⟩ := (h _ hnear).2 A hA hB
  have hp : 1 ≤ L^D / L^3 := by
    rw [one_le_div (pow_pos hpos _)]
    simpa only [Real.rpow_ofNat] using Real.rpow_le_rpow_of_exponent_le hl.le hD
  change L^D / L^3 * (L⁻¹)^m ≤ markPrice L at hs
  change 36 * L^(3:ℝ) ≤ L^cutoff at hr
  change A^2 < L at hB
  rw [Real.rpow_ofNat] at hr
  have he : L = (β:ℝ)^j := Nat.cast_pow _ _
  refine ⟨d,configure_template s e u y hA (hB.trans_eq he) hβ' hj.ne' hC hb
    (by positivity) ?_ hc ?_ hm ?_ ?_ ?_⟩
  · rwa [← he]
  · rwa [← he]
  · rwa [← he]
  · rwa [← he]
  rw [← he]
  exact hw'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
