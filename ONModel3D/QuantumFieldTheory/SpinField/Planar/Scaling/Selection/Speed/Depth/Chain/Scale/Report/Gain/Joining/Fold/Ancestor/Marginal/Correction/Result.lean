module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Correction.Expense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Correction.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Panel.Ledger


/-! For every exterior observation the full-box posterior and the next moving potential agree after a common exterior renormalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Correction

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

def error (k N : ℕ) (c L D ε : ℝ) :=
  extra k (cost k (base N k D)) (Panel.price k N c L D ε)

set_option maxHeartbeats 1200000 in
theorem result (hν : IsFreeBoundaryState betaChi ν)
    (hp : Update.Ring.Physical ν η) (m k r : ℕ) (hr : 0 < r) (hd : 0 < δ) :
    ∃ c > (0:ℝ), ∃ L > (0:ℝ), ∀ᶠ N : ℕ in atTop,
      ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
        {K : Channel (width m) A} {q : ℕ → Letters A} {κ : ℝ} {S : ℕ}
        (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ)
        (j : ℕ) (ht : Step ν hc (q j) (q (j+1)) η),
        Step ν hc (q j) (q (j+1)) (display hν).choose → Homogeneous (q (j+1)) →
        ∀ (Y : Jet.Field q) (F : Jet.Law A S) {D ε : ℝ}, 1 ≤ D → 0 ≤ ε →
        Panel.Dynamics hc hκ hq j ht.homogeneous ht.push Y F k (reserve k r) δ D ε →
        ∀ {I : Type} {d : Word A N → I}, Reveals d →
        let H := fun i => Jet.layers hκ hq Y i j
        let G := fun i => Jet.layers hκ hq Y i (j+1)
        let p := table (q (j+1)) (positive (hq (j+1)) hκ) (box N)
        let W := Node.prediction hc (positive (hq j) hκ) H N
        ∃ L₀ : Word A N → WordJet.Direction,
          (∀ x y, d x = d y → L₀ x = L₀ y) ∧
          (∀ x, PowerSeries.constantCoeff (L₀ x) = 1) ∧
          BoundedJet p k r (error k N c L D ε)
            (fun x => Marginal.weight G N x - W x * L₀ x) := by
  have h₂ : 2 ≤ reserve k r :=
    (by omega : 2 ≤ 2*(2*r)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  obtain ⟨c,hc,L,hL,hg⟩ := Panel.ledger hν hp m k _ h₂ hd
  refine ⟨c,hc,L,hL,?_⟩
  filter_upwards [hg] with N hN A _ _ _ _ K q κ S hi hκ hq j ht ht' hz Y F D ε hD he hy I d hd' H G p W
  let V := energySeries G N
  have hv := energy_zero G N
  have hw := Node.prediction_one hi (positive (hq j) hκ) H N
  let f := fun x => V x - logOf (W x)
  refine ⟨factor p d f,fun _ _ h => same p d f h,unit p d (discrepancy hv hw),?_⟩
  have h₃ : max 2 ((k+1)*(2*r)) ≤ reserve k r := max_le h₂
    (Nat.mul_le_mul_left _ (by omega))
  have hV := weight_bound (positive (hq (j+1)) hκ) hz N
    (by omega : 0 < 2*r) hd (zero_lt_one.trans_le hD)
    (H := G) (k := k) (fun i h => (hy i h).2.1.mono h₃ le_rfl le_rfl)
  exact expense hd' hr (Panel.price_pos k N c hL hD he) hv hw hV
    (hN hi hκ hq j ht ht' hz Y F hD he hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Correction
end
