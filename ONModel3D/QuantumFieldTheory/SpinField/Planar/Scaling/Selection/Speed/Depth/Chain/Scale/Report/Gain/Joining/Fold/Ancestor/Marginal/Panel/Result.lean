module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Panel.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Field.Result
import Mathlib.Tactic.Positivity

/-! The logarithm of the coarse density differs from the actual finite posterior logarithm by an exterior function, a transported trajectory error and an exponentially small panel error. -/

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

def level (n k : ℕ) := max (Field.levels n k) (Strip.count n k)

theorem level_le (n k : ℕ) : k ≤ level n k :=
  (Field.level_le n k).trans (le_max_left ..)

set_option maxHeartbeats 1000000 in
theorem result {ν : ProbabilityMeasure Ω} {η : ℝ} (hν : IsFreeBoundaryState betaChi ν)
    (hp : Update.Ring.Physical ν η) (m n k : ℕ) (hk : 2 ≤ k) (hd : 0 < δ) :
    ∃ c > (0:ℝ), ∃ L > (0:ℝ), ∀ᶠ N : ℕ in atTop,
      ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
        {K : Channel (width m) A} {q : ℕ → Letters A} {κ : ℝ} {S : ℕ}
        (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ)
        (j : ℕ) (ht : Step ν hc (q j) (q (j+1)) η),
        Step ν hc (q j) (q (j+1)) (display hν).choose → Homogeneous (q (j+1)) →
        ∀ (Y : Jet.Field q) (F : Jet.Law A S) {D ε : ℝ},
        1 ≤ D →
        (∀ i ≤ n, Decays (q j) (level n k) δ D (Jet.layers hκ hq Y i j)) →
        Decays (q (j+1)) k δ D (Jet.layers hκ hq Y n (j+1)) →
        Source.Bound (q (j+1)) k δ ε (Y n (j+1) -
          (advance ht.homogeneous (positive (hq j) hκ) ht.push (Y n j) +
            Feedback.summed (q (j+1)) (Jet.source hc hκ hq Y F n j).1)) →
        Discard (table (q (j+1)) (positive (hq (j+1)) hκ) (box N)) k
          ((box N).card * (ε + L*D^(n+1)*exp (-(c*N))))
          (fun x => energy (Jet.layers hκ hq Y n (j+1)) N x -
            coeff (n+1) (logOf (Node.prediction hc (positive (hq j) hκ)
              (fun i => Jet.layers hκ hq Y i j) N x))) := by
  obtain ⟨a,ha,L,hL,hf⟩ := Field.result hp m n k hk hd
  obtain ⟨b,hb,hg⟩ := Strip.result hν m n k (by omega) hd
  let c := min δ (min a b)
  have hc := lt_min hd (lt_min ha hb)
  have hw := Strip.gain_pos n
  refine ⟨c/32,div_pos hc (by norm_num),2+L+Strip.gain n,by positivity,?_⟩
  obtain ⟨M,hM⟩ := eventually_atTop.1 hg
  filter_upwards [eventually_ge_atTop (32+8*M)] with N hN A _ _ _ _ K q κ S
    hi hκ hq j ht ht' hh Y F D ε hD hY hY' he
  let hz := positive (hq (j+1)) hκ
  let hr := positive (hq j) hκ
  have hD' := zero_lt_one.trans_le hD
  have hε := he.nonneg
  obtain ⟨v,hv⟩ := hf hi hκ hq j ht Y F hD (fun i h =>
    (hY i h).mono (le_max_left _ _) le_rfl le_rfl) (N/8)
  refine assemble hz hi hr (by omega) (by unfold c; positivity) ?_
  intro u hu
  have h₁ := periphery hz hh hk hd hY' he (by omega : N/16 ≤ N/8) (by omega) u
  have h₂ := centered hz hh (by omega : 8*(N/8) ≤ N) u (F := partialWord _ _) (G := Node.surface _ _ _ _ _) hv
  have h₃ := hM (N/8) (by omega) hi hr hz ht' hD
    (H := fun i => Jet.layers hκ hq Y i j)
    (fun i h => (hY i h).mono (le_max_right _ _) le_rfl le_rfl)
    (by omega : 8*(N/8) ≤ N) (by omega) hu
  refine (triangle (by omega) h₁ h₂ h₃).mono ?_
  exact estimate hD hL hc (min_le_left ..) (min_le_of_right_le (min_le_left ..))
    (min_le_of_right_le (min_le_right ..)) (by omega) (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Panel
end
