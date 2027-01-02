module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Reference.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Reference.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Reference.Ledger
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Tile.Compare
import Mathlib.Tactic.Linarith

/-! Every further refinement of either reference spin admits one cost on the whole moving window. The physical quotient is exact, and the product of the corresponding measured readings has arbitrary prescribed accuracy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Reference

set_option maxHeartbeats 1200000
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1536

open Critical Filter Finset Meet Network Selection.Path Selection.Path.Series
open Selection.Reference (Expansion)
open Network.Flow (Frame Wide Tuning)
open Meet.Resolvent (Sequence)
open Density.Graph
open WordJet PowerSeries
open Real (exp log)
open scoped Classical Topology

variable {κ X A : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Frame κ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ℕ} {w J : ℕ → ℝ} {o : F.Tables} {u : Wide}
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {q : Family ℕ X (Table.Map F.Tone)}
    {v : Family ℕ X X} {d : ℕ → X}
    {m k M j s : ℕ} {B G : ℝ}

variable [Fintype A] {mark : Fin 2 → A → ℝ} {U : ℤ → Expansion ℕ A X}
    {a : ℤ} {x : X}

def chain (o : F.Tables) (u : Wide) (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (q : Family ℕ X (Table.Map F.Tone)) (s n : ℕ) (x : X) (a : ℤ) (d : ℕ) :=
  ∏ i ∈ range d, Ratio.factor o u R q s n x (a-i) 1

def Priced (F : Frame κ) (mark : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X)
    (k s j : ℕ) (W B G : ℝ) : Prop :=
  ∀ a : ℤ, |(a:ℝ)| ≤ B*W → ∀ d : ℕ, (d:ℝ) ≤ B*W → ∀ x : X, ‖x‖ ≤ 1 →
    constantCoeff (Ratio.weight F mark U s j x a d) ≠ 0 ∧
      testNorm k 1 (Ratio.physical F mark U s j x a d) ≤ exp (G*W)

def Refined (w : ℕ → ℝ) (mark : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X)
    (o : F.Tables) (u : Wide) (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (q : Family ℕ X (Table.Map F.Tone)) (k M s j : ℕ) (B G : ℝ) : Prop :=
  Priced F mark U k s j (window w s) B G ∧
    ∀ a : ℤ, |(a:ℝ)| ≤ B*window w s → ∀ d : ℕ, (d:ℝ) ≤ B*window w s →
      ∀ x : X, ‖x‖ ≤ 1 → ∀ n ≥ k, testNorm k 1 (chain o u R q s n x a d) ≤ exp (G*window w s) ∧
        testNorm k 1 (chain o u R q s n x a d - Ratio.physical F mark U s j x a d) ≤ w s^M

private theorem times {W : ℝ} (hw : 0 ≤ W) (ha : |(a:ℝ)| ≤ B*W) {d : ℕ}
    (hd : (d:ℝ) ≤ B*W) {i : ℕ} (hi : i ≤ d) : |((a-i:ℤ):ℝ)| ≤ 2*|B| * W := by
  rw [Int.cast_sub,Int.cast_natCast]
  refine (abs_sub ..).trans ?_
  have h₀ : |(i:ℝ)| = (i:ℝ) := abs_of_nonneg (Nat.cast_nonneg i)
  rw [h₀]
  linarith only [ha,hd,Nat.cast_le (α := ℝ) |>.mpr hi,
    mul_le_mul_of_nonneg_right (le_abs_self B) hw]

theorem refined (hw : PositiveScale l w) (hc : Ratio.Calibrated l w mark U o u R q)
    (hG : 1 ≤ G) (h : Factors l w o u R q 1 k (2*|B|) G) (M : ℕ) :
    ∀ᶠ D in atTop, ∀ᶠ s in l,
      Refined w mark U o u R q k M s (depth w D s) B (charge k B (2*(G+1))) := by
  obtain ⟨p,hp⟩ := Lag.Puncture.Tile.rate hw 1 (charge k B (2*(G+1))) M
  filter_upwards [hc 0 k p B,hc 1 k p (2*|B|)] with D h₀ h₁
  filter_upwards [h₀,h₁,h,hp,hw.pos,hw.large,hw.zero.eventually_le_const zero_lt_one]
    with s h₀ h₁ h hp hs hw' hw₁
  let W := window w s
  let j := depth w D s
  have hw₀ : 0 ≤ W := zero_le_one.trans hw'
  have he₀ := pow_nonneg hs.le p
  have he : exp (charge k B (2*(G+1)) * W) * w s^p ≤ w s^M := by
    rw [one_mul] at hp
    exact hp.trans (half_le_self (pow_nonneg hs.le M))
  have hz (a : ℤ) (ha : |(a:ℝ)| ≤ B*W) (d : ℕ) (hd : (d:ℝ) ≤ B*W)
      (x : X) (hx : ‖x‖ ≤ 1) (i : ℕ) (hi : i ≤ d) :
      constantCoeff (Ratio.weight F mark U s j x a i) ≠ 0 := by
    cases i with
    | zero => exact (h₀ a ha x hx).1
    | succ i =>
      rw [← weight_shift F mark U s j x a i 1]
      exact (h₁ _ (times hw₀ ha hd (Nat.le_of_succ_le hi)) x hx).1
  have bill (a : ℤ) (ha : |(a:ℝ)| ≤ B*W) (d : ℕ) (hd : (d:ℝ) ≤ B*W)
      (x : X) (hx : ‖x‖ ≤ 1) (n : ℕ) (hn : k ≤ n) :
      Paid k 1 (exp (charge k B (2*(G+1))*W)) (exp (charge k B (2*(G+1))*W)*w s^p)
        (chain o u R q s n x a d) (Ratio.physical F mark U s j x a d) := by
    rw [← physical_product (hz a ha d hd x hx)]
    refine ledger (f := fun i => Ratio.factor o u R q s n x (a-i) 1)
      (g := fun i => Ratio.physical F mark U s j x (a-i) 1)
      (by linarith only [hG]) hw₀ hd he₀ ?_
    intro i hi
    have ha' := times hw₀ ha hd hi.le
    obtain ⟨hu,hv⟩ := h n hn x hx (a-i) ha'
    exact (shrink_change (Real.one_le_exp hw₀) hG hu hv ((h₁ _ ha' x hx).2 n hn)
      (pow_le_one₀ hs.le hw₁)).2
  refine ⟨fun a ha d hd x hx => ⟨hz a ha d hd x hx d le_rfl,
    (bill a ha d hd x hx k le_rfl).2.1⟩,fun a ha d hd x hx n hn => ?_⟩
  have hh := bill a ha d hd x hx n hn
  exact ⟨hh.1,hh.2.2.trans he⟩

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r : ℕ} {N : Tuning κ} {V : Flow.Family → ℝ}
    (H : F.Solvable ι N r o V)
    (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hm : ∀ k, Lag.Clock.Motion l w J k R d v) (hf : Period.Forward l w J R v)
    (hp : BoundedCoeff l q) (ht : Move.Translates l w d q (fun s => q (s+1)))
    (ho : Tendsto (fun s => origin (q s)) l (𝓝 (F.slice o u.width)))

include H hw hJ hm hf hp ht ho in
theorem growth (h₁ : V (F.gaugePair 1 1) ≠ 0)
    (hc : Ratio.Calibrated l w mark U o u R q) (k : ℕ) (B : ℝ) :
    ∃ G ≥ (1:ℝ), ∀ M, ∀ᶠ D in atTop, ∀ᶠ s in l,
      Refined w mark U o u R q k M s (depth w D s) B G := by
  obtain ⟨G,hG,h⟩ := factors H hw hJ hm hf hp ht ho h₁ k (2*|B|)
  exact ⟨_,charge_ge k B (show 1 ≤ 2*(G+1) by linarith only [hG]),refined hw hc hG h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Reference
end
