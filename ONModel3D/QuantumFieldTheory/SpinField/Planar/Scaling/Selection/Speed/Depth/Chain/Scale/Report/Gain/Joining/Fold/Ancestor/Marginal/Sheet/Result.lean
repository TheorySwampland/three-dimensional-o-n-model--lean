module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Sheet.Pull


/-! The one-step marginal error on the actual joint law for every sufficiently large parent box, with both time and volume errors displayed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Sheet

open Finset PowerSeries WordJet UniqueCFT.Report Reference
open WordJet.Refine (project)
open Recovery.Layer.Band.Tree (combine le_combine)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier (Decays)
open Chain.Scale.Report.Gain.Carrier.Balance (attach display)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Taylor (table kernel)
open Meet.Reading (positive)
open Update (Layers)
open Update.Ring (Step)
open Correction (cost base reciprocal Reveals)
open scoped Classical

variable {A I : Type} {k m N r s : ℕ} {δ D E : ℝ}

open Filter MeasureTheory NonGaussian
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {η : ℝ}

def order (k r : ℕ) := max (Panel.high k (Correction.reserve k (2*(2*r)))) (demand k r)

theorem order_two (k r : ℕ) : 2 ≤ order k r :=
  (le_max_left _ _).trans (le_max_right ..)

def Inputs {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {K : Channel (width m) A} {q : ℕ → Letters A} {κ : ℝ} {S : ℕ}
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ)
    (j : ℕ) (hh : Homogeneous (q j)) (ht : K.push (q j) = q (j+1))
    (Y : Jet.Field q) (F : Jet.Law A S) (k r : ℕ) (δ D ε : ℝ) :=
  ∀ i < k,
    Decays (q j) (order k r) δ D (Jet.layers hκ hq Y i j) ∧
    Decays (q (j+1)) (order k r) δ D (Jet.layers hκ hq Y i (j+1)) ∧
    Source.Bound (q (j+1)) (order k r) δ ε (Y i (j+1) -
      (Chain.Scale.Report.Gain.Carrier.advance hh (positive (hq j) hκ) ht (Y i j) +
        Chain.Scale.Report.Gain.Carrier.Feedback.summed (q (j+1))
          (Jet.source hc hκ hq Y F i j).1))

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
        Inputs hc hκ hq j ht.homogeneous ht.push Y F k r δ D ε →
        ∀ {I : Type} {d : Word A N → I}, Reveals d →
        Ready hc (positive (hq j) hκ) (positive (hq (j+1)) hκ)
          (fun i => Jet.layers hκ hq Y i j) (fun i => Jet.layers hκ hq Y i (j+1)) d k r
          (Correction.error k N c L D ε) (budget k (combine N m) D) := by
  obtain ⟨c,hc,L,hL,hg⟩ := Correction.result hν hp m k (2*(2*r)) (by omega) hd
  refine ⟨c,hc,L,hL,?_⟩
  filter_upwards [hg] with N hN A _ _ _ _ K q κ S hi hκ hq j ht ht' hz Y F D ε hD he hy I d hd'
  have h₁ : Correction.reserve k (2*(2*r)) ≤ order k r :=
    (Panel.high_le k _).trans (le_max_left ..)
  obtain ⟨L₀,hl,h₀,he'⟩ := hN hi hκ hq j ht ht' hz Y F hD he
    (fun i h => ⟨(hy i h).1.mono (le_max_left ..) le_rfl le_rfl,
      (hy i h).2.1.mono h₁ le_rfl le_rfl,(hy i h).2.2.mono h₁ le_rfl le_rfl⟩) hd'
  exact pull hi _ _ ht.homogeneous hz ht.push hd (zero_lt_one.trans_le hD) hr
    (fun i h => (hy i h).1.mono (le_max_right ..) le_rfl le_rfl)
    (fun i h => (hy i h).2.1.mono (le_max_right ..) le_rfl le_rfl) hl h₀ he'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Sheet
end
