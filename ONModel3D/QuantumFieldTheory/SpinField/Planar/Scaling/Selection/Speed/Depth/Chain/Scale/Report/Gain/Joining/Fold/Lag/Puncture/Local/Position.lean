module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Condition.Collect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Condition.Gate

/-! Use the inner strip whenever the insertion is separated from it. Otherwise the outer strip encloses the entire insertion box and the original magnetic point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture

open Critical Finset PowerSeries WordJet TreeJet Reference
open Fold.Density.Still (gate)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (Index shell district thickness)
open Condition (predicted others leading term response)
open scoped Classical

variable {A X : Type} [Fintype A] [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m j k s g B : ℕ} {K : Channel (width m) A}
    {p : List Signal.Mark} {S : Finset Site} {c : Site} {R : ℝ}
    {Q : Model (↥S → A)} {U : ℤ → Reference.Expansion ℕ A X}
local notation "H₀" => thickness 4 j
local notation "Y₀" => shell m g H₀
variable (hr : Expense.Record K g j p)
    (h : Survey.sites K (shell m g (thickness 4 j)) p ⊆ S) (mark : Fin 2 → A → ℝ) (x : X)
    (hv : StatisticalMechanics.move c (box (j^2)) ⊆ S)
    (V : (↥(box (j^2)) → A) → Direction)
    (hq : Condition.Rule Q K B j k R)
    (hB : TreeJet.Layout.budget m 1 ≤ B)
    (hs : S ⊆ box (Probe.size B j))
local notation "M₀" => signal h mark U s j x
local notation "Z₀" => Relay.center Q (V ∘ crop hv)
local notation "G₀" => Density.Still.gate h
variable (hp : Condition.Controls Q (Density.Still.gate h) (signal h mark U s j x)
      (Relay.center Q (V ∘ crop hv)) k R)
include hr hq hB hs hp

set_option maxHeartbeats 1400000

theorem erase_term (i : Index p) (hi : distant g c (p.get i)) :
    testNorm k 1 (term Q G₀ M₀ Z₀ i) ≤ R⁻¹ := by
  let L := Strip.inset H₀
  have ht := Condition.assigned hq hB hs hr h i L
  refine hp.remove ht (signal_local U h mark x s i L) (centered_local Q hv V _ ?_)
  exact fun _ hy hz => disjoint_left.mp (distant_disjoint hr hi) hy
    (Survey.district_mono m g H₀ (p.get i) L.right hz)

theorem recover_term (hj : 4 ≤ j) (i : Index p) :
    testNorm k 1 (leading Q G₀ M₀ Z₀ + term Q G₀ M₀ Z₀ i -
      Q.law (others Q G₀ M₀ i * (M₀ i * Z₀))) ≤ R⁻¹ + R⁻¹ := by
  rcases Strip.either m g (p.get i) c hj with h₀|h₁
  · let L := Strip.inset H₀
    have ht := Condition.assigned hq hB hs hr h i L
    refine hp.restore ht (signal_local U h mark x s i L)
      (others_local Q h M₀ hr i L) (.inr (centered_local Q hv V _ ?_))
    exact fun _ hy hz => disjoint_left.mp h₀ hy hz
  let L := Strip.outset H₀
  have ht := Condition.assigned hq hB hs hr h i L
  exact hp.restore ht (signal_local U h mark x s i L)
    (others_local Q h M₀ hr i L) (.inl (centered_local Q hv V _ h₁))

theorem distant_response (he : ∀ i : Index p, distant g c (p.get i)) :
    testNorm k 1 (response Q G₀ M₀ Z₀ - leading Q G₀ M₀ Z₀) ≤ j*R⁻¹ := by
  have hn : 0 ≤ R := le_trans (by norm_num : (0:ℝ) ≤ 64) hq.large
  have hc : Fintype.card (Index p) ≤ j := by simpa [Index] using hr.parcel.count
  exact Condition.all_distant Q G₀ M₀ Z₀ hn hc
    fun i => erase_term hr h mark x hv V hq hB hs hp i (he i)

theorem close_response (hj : 4 ≤ j) (i : Index p) (hi : ¬ distant g c (p.get i)) :
    testNorm k 1 (Q.law (∏ b, predicted Q G₀ M₀ b) - Q.law (others Q G₀ M₀ i * M₀ i)) ≤ R⁻¹ ∧
    testNorm k 1 (response Q G₀ M₀ Z₀ - Q.law (others Q G₀ M₀ i * (M₀ i * Z₀))) ≤
      (j+2:ℝ)*R⁻¹ := by
  let L := Strip.inset H₀
  have ht := Condition.assigned hq hB hs hr h i L
  have hc : Fintype.card (Index p) ≤ j := by simpa [Index] using hr.parcel.count
  exact ⟨hp.plain ht (signal_local U h mark x s i L) (others_local Q h M₀ hr i L),
    Condition.one_close Q G₀ M₀ Z₀ (zero_le_one.trans ht.one) hc i
      (fun b hne => erase_term hr h mark x hv V hq hB hs hp b
        (others_distant hr.parcel.gaps.2.2.1 hi hne))
      (recover_term hr h mark x hv V hq hB hs hp hj i)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture
end
