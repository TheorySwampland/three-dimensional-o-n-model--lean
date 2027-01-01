module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Pair

/-! One enlargement of the active radius gives arbitrary exponential precision simultaneously for the two tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central vary)
open Chain.Scale.Report.Gain.Carrier (Decays)
open scoped Classical

open Meet.Green (discount discount_pos)
open Meet.Reading (positive Hilbert)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (advance)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Actual.Jet (Fields Laws Solvers Engine Stage Tame input following layers factor_pos maximum maximum_pos factor_le)
open Word.Arm (Sampling)
open Real (exp)
open scoped RealInnerProductSpace Topology

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {N m n k : ℕ}
    {K : Channel (width m) A} {κ r r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y V : Fields X q} {F T : Laws A X S} {w₀ w : Solvers q S X} {ξ : X}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ}

set_option maxHeartbeats 900000

namespace Posterior

variable (b : Actual.Jet.Series l R β hc hκ hq hh D hN hs u w₀ r₀ Y F)

open Actual.Jet (point)
open Actual.Update.Ring (Step)
open Recovery.Letter (Word)
open WordJet (Direction)
variable (hr : Update.Ring.Physical ν η) (ht : ∀ᶠ s in l, ∀ i < 2*R s, Step ν hc (q s i) (q s (i+1)) η)


open Recovery.Layer.Band.Tree (combine le_combine)
open Actual.Update.Ring (combine_mono)
open Actual.Reverse (Test lift)
open Actual.Ancestor (reverseStep)
open Actual.Ancestor.Insert (coarse fine)

include b hr ht in
theorem physical {L : ℕ → ℝ} (hL : Tendsto L l atTop) {B : ℝ} (hB : 0 ≤ B)
    (j k : ℕ) (hk : 0 < k) :
    ∃ t : ℕ, 2 ≤ t ∧ ∃ E ≥ (0:ℝ), ∀ A₀ : ℝ, ∀ᶠ s in l,
      ∀ x, ‖x‖ ≤ 1 → ∀ i < 2*R s, (((i:ℤ)-R s).natAbs:ℝ) ≤ B*L s →
      ∀ {n N : ℕ}, (combine n m:ℝ) ≤ exp (B*L s) →
      ∀ (hn : combine n m ≤ N) (hN : radius B (L s) ≤ N)
        (f : Test A n), (∀ z, |f z| ≤ 1) → ∀ g : Word A (combine n m) → Direction,
      Envelope (q s i) j t (exp (B*L s)) g →
        let a := (le_combine n m).trans hn
        let G := crop (combine_mono m a) g
        let y := point hκ (hq s) (Y s x) (F s x) i
        let P := tableAt (m := m) (positive (hq s i) hκ) N
        let W := background y m N
        Clip (q s (i+1)) j k (exp (E*L s)) (exp (-(A₀*L s))) hN
          (coarse P (channel hc N) W G (lift a f)) ∧
        Clip (q s (i+1)) j k (exp (E*L s)) (exp (-(A₀*L s))) hN
          (reverseStep P (channel hc N) W (fine (channel hc N) G (lift a f))) := by
  obtain ⟨t,ht',E,hE,h⟩ := window b hr ht hL hB j k hk
  refine ⟨t,ht',E,hE,fun A₀ => ?_⟩
  filter_upwards [h A₀,enough hL hB 0] with s h he x hx i hi hi' n N hn hn' hN f hf g hg
  have hm := (he.2 _ hn).1
  exact pair hc (positive (hq s i) hκ) (positive (hq s (i+1)) hκ)
    (point hκ (hq s) (Y s x) (F s x) i) hm hN hk (by omega)
    (fun G hG => h x hx i hi hi' hn hn' hN hG) f hf g hg

end Posterior

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
