module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Aligned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Selection
import Mathlib.Tactic.Positivity

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.ClearFrame

/-! Select the first annular rows from the unrestricted tolerance with a fixed support avoiding ties, before the long exponent is chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Price (freeBook free_rows free_book extendRow)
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

variable {m : ℕ} {D : ℝ}
local notation "cutoff" => (((m+2)*2:ℕ):ℝ)

theorem free_aligned_selection (s : Spectrum Q Δ) [FiniteDimensional ℝ (low Q Δ cutoff)]
    (e : OrthonormalBasis κ ℝ (low Q Δ cutoff))
    (u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal cutoff))
    (y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hw : Measured ν S f) (hQ : Q ∈ clusterLaws ν S f) (hA : 4096 ≤ A)
    (ha : 0 < a) (hab : a < b) (hb : b ≤ Mobius.Table.unit/2)
    (hβ : 1 < β) (hm : 20 ≤ m) (hD : 3 ≤ D) (hd : D < (m:ℝ)) :
    ∃ c : κ → Label a b →₀ ℝ, freeBook s e c ∧ ∀ᶠ j : ℕ in atTop,
      ∃ d : κ → Outside →₀ ℝ, ∃ t : Template s e u y a b A β j c d
        (((β:ℝ)^j)^D / ((β:ℝ)^j)^3), t.spacious ∧
          ∃ k, t.frame.ends.unit.val = (Slot.scale t.frame k).val := by
  obtain ⟨c₀,hproj,hnear⟩ := free_rows e s.system
    (Network.Template.dense_of_cluster hν hS hf hQ s.system ha hab
      (hb.trans_lt (by unfold Mobius.Table.unit; norm_num))) one_pos
  let c := extendRow ∘ c₀
  have hc : Lift e s (averaged s.system s.orthogonal e c) 1 :=
    ⟨Eliminate.averaged_project s.system s.orthogonal e hproj,
      Eliminate.averaged_near s.system s.orthogonal e hnear,
      Eliminate.realize_turn s.system s.orthogonal e c⟩
  have h₀ := Mobius.Table.Power.weights_annular e hm hν hS hf hw hQ s.system hb hc.project hc.near
  have ht := tendsto_pow_atTop_atTop_of_one_lt hβ
  have hu := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  have hP : 3 < cutoff := hD.trans_lt (hd.trans_le
    (by exact_mod_cast (show m ≤ (m+2)*2 by omega)))
  refine ⟨c,free_book s e c₀,?_⟩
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
  refine ⟨d,aligned_template s e u y hA (hB.trans_eq he) hβ' hj.ne' hC hb
    (by positivity) ?_ hc ?_ hm ?_ ?_ ?_⟩
  · rwa [← he]
  · rwa [← he]
  · rwa [← he]
  · rwa [← he]
  rw [← he]
  exact hw'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
