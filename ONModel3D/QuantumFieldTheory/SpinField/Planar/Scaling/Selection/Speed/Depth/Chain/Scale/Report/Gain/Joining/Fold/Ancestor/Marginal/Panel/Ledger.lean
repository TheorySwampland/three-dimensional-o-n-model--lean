module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Panel.All


/-! The entire finite jet uses a common logarithmic bound. All thresholds and constants are independent of the direction and the moving time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Panel

open Finset Reference UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Update (Layers)
open Meet.Taylor (table)
open Real (exp)
open scoped Classical

variable {A I : Type} {m N n s r d k : ℕ} {u : Site} {M D B c δ : ℝ}

open Meet.Reading (Hilbert positive)
open Tier (lo)
open Update.Ring (Step)
open Strip (includeTest halfway)
open StatisticalMechanics (move)
open PowerSeries (coeff logOf)

variable {ε : ℝ}

open Filter MeasureTheory NonGaussian
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {η : ℝ}

set_option maxHeartbeats 1100000 in
theorem ledger (hν : IsFreeBoundaryState betaChi ν)
    (hp : Update.Ring.Physical ν η) (m k r : ℕ) (hr : 2 ≤ r) (hd : 0 < δ) :
    ∃ c > (0:ℝ), ∃ L > (0:ℝ), ∀ᶠ N : ℕ in atTop,
      ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
        {K : Channel (width m) A} {q : ℕ → Letters A} {κ : ℝ} {S : ℕ}
        (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ)
        (j : ℕ) (ht : Step ν hc (q j) (q (j+1)) η),
        Step ν hc (q j) (q (j+1)) (display hν).choose → Homogeneous (q (j+1)) →
        ∀ (Y : Jet.Field q) (F : Jet.Law A S) {D ε : ℝ}, 1 ≤ D → 0 ≤ ε →
        Dynamics hc hκ hq j ht.homogeneous ht.push Y F k r δ D ε →
        ∀ i ≤ k, Discard (table (q (j+1)) (positive (hq (j+1)) hκ) (box N)) r
          (price k N c L D ε)
          (fun x => coeff i (energySeries (fun i => Jet.layers hκ hq Y i (j+1)) N x -
            logOf (Node.prediction hc (positive (hq j) hκ)
              (fun i => Jet.layers hκ hq Y i j) N x))) := by
  choose c hc L hL hh using fun i => result hν hp m i r hr hd
  have hI : (range (k+1)).Nonempty := ⟨k,mem_range_succ_iff.mpr le_rfl⟩
  obtain ⟨a,_,ha⟩ := exists_min_image _ c hI
  obtain ⟨b,_,hb⟩ := exists_max_image _ L hI
  refine ⟨c a,hc a,L b,hL b,?_⟩
  filter_upwards [(eventually_all_finset (range (k+1))).mpr (fun i _ => hh i)]
    with N hN A _ _ _ _ K q κ S hi hκ hq j ht ht' hz Y F D ε hD he hy i hki
  simp only [map_sub]
  cases i with
  | zero =>
    simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply,energy_zero,
      PowerSeries.constantCoeff_logOf (Node.prediction_one ..),sub_zero]
    exact Discard.of_away (fun _ _ _ => rfl) (price_pos _ _ _ (hL b) hD he).le
  | succ i =>
    have hm := mem_range_succ_iff.mpr (by omega : i ≤ k)
    have hu : level i r ≤ high k r := le_sup (f := fun j => level j r) hm
    simp only [energy_succ]
    refine (hN i hm hi hκ hq j ht ht' hz Y F hD (fun t ht =>
      (hy t (by omega)).1.mono hu le_rfl le_rfl) (hy i hki).2.1 (hy i hki).2.2).mono ?_
    exact price_mono (ha i hm) (hL i) (hb i hm) hD he (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Panel
end
