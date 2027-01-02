module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Reference.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Reference.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Formula
import Mathlib.Tactic.Linarith

/-! Transfer the fixed shortening of both original magnetic labels to the observed calibration, at any prescribed accuracy. -/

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

def Quoted (w : ℕ → ℝ) (mark : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X)
    (o : F.Tables) (u : Wide) (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (q : Family ℕ X (Table.Map F.Tone)) (m k M s j : ℕ) (B : ℝ) : Prop :=
  ∀ a : ℤ, |(a:ℝ)| ≤ B * window w s → ∀ x : X, ‖x‖ ≤ 1 →
    constantCoeff (Ratio.weight F mark U s j x a m) ≠ 0 ∧ ∀ n ≥ k,
      Paid k 1 (2*exp (window w s)) (w s^M)
        (Ratio.factor o u R q s n x a m) (Ratio.physical F mark U s j x a m)

theorem quote (hw : PositiveScale l w) (hc : Ratio.Calibrated l w mark U o u R q)
    (h : Factors l w o u R q m k B G) (M : ℕ) :
    ∀ᶠ D in atTop, ∀ᶠ s in l,
      Quoted w mark U o u R q m k M s (depth w D s) B := by
  filter_upwards [hc m k M B] with D hD
  filter_upwards [h,hD,hw.large,hw.pos,hw.zero.eventually_le_const zero_lt_one]
    with s hs hD hw' hp ht a ha x hx
  obtain ⟨hn,he⟩ := hD a ha x hx
  refine ⟨hn,fun n hkn => ?_⟩
  have hu := (hs n hkn x hx a ha).2
  have hv := he n hkn
  have hb : w s^M ≤ exp (window w s) := (pow_le_one₀ hp.le ht).trans
    (Real.one_le_exp (zero_le_one.trans hw'))
  have hl := (map_sub_le_add (testNorm k 1) _ _).trans (add_le_add hu (hv.trans hb))
  rw [sub_sub_cancel,← two_mul] at hl
  exact ⟨hu.trans (le_mul_of_one_le_left (Real.exp_pos _).le one_le_two),hl,hv⟩

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r : ℕ} {N : Tuning κ} {V : Flow.Family → ℝ}
    (H : F.Solvable ι N r o V)
    (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hm : ∀ k, Lag.Clock.Motion l w J k R d v) (hf : Period.Forward l w J R v)
    (hp : BoundedCoeff l q) (ht : Move.Translates l w d q (fun s => q (s+1)))
    (ho : Tendsto (fun s => origin (q s)) l (𝓝 (F.slice o u.width)))

include H hw hJ hm hf hp ht ho in
theorem apart (hc : Ratio.Calibrated l w mark U o u R q)
    (hF : F.Paid N F.bound) (k M : ℕ) (B : ℝ) :
    ∀ᶠ D in atTop, ∀ᶠ s in l,
      Quoted w mark U o u R q N.apart k M s (depth w D s) B := by
  have he : Flow.bounded ((F.couples o N.apart).form V) 1 = V (F.gaugePair N.apart 1) := by
    rw [Flow.bounded_finite]
    exact (F.scale_read o (F.gaugePair N.apart) .of_discrete (fun _ => 1) measurable_const V 1
      (by rw [abs_one,one_mul]; exact hF.apart 1)).trans (one_mul _)
  have hn : V (F.gaugePair N.apart 1) ≠ 0 := by rw [← he]; exact H.apart
  obtain ⟨_,_,h⟩ := factors H hw hJ hm hf hp ht ho hn k B
  exact quote hw hc h M

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Reference
end
