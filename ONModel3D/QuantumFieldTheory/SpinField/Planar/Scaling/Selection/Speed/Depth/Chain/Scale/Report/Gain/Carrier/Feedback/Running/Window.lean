module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior.Interval
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Start
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Reverse comparison on a physical sequence needs the recorded
realizations on logarithmic windows. Its use of the running rule
is confined to producing those realizations. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior

open Filter Real MeasureTheory NonGaussian Reference
open Critical Recovery.Layer.Band
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet (PositiveScale)
open Variation (shifted)
open scoped Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} {K : Channel (width m) A}

def Available (ν : ProbabilityMeasure (SpinConfiguration 2)) (hc : Meet.Mixing.Interior K)
    (ε : ℝ) (l : Filter ℕ) (w : ℕ → ℝ) (q : ℕ → ℤ → Letters A) : Prop :=
  ∀ L₀ : ℕ, ∀ W : ℝ, ∀ᶠ n in l, ∀ j : ℤ, (j.natAbs:ℝ) ≤ W * Meet.window w n →
    ∀ T : ℕ, (T:ℝ) ≤ W * Meet.window w n → Temporal.Realized ν hc (q n j) ε L₀ T

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hc : Meet.Mixing.Interior K}
    {ε κ C : ℝ} {l : Filter ℕ} {w : ℕ → ℝ} {q p : ℕ → ℤ → Letters A} {v : Letters A}

theorem Available.along (u : Available ν hc ε l w q) (L₀ : ℕ)
    (hw : PositiveScale l w) {m' : ℕ} (hm' : 0 < m') (D : Detector A X)
    (B : ℝ) (hC : 0 < C) (k a : ℕ) (σ : ℝ) (hp : Track l w K v p κ) (hq : Track l w K v q κ) :
    ∀ᶠ s in sample l w m' B, controls D p q k a σ (2*C) s →
      ∀ j : ℤ, (j.natAbs:ℝ) ≤ C * (1-log (price D p q s)) →
      ∀ T : ℕ, (T:ℝ) ≤ C * (1-log (price D p q s)) →
      Interval ν hc κ ε L₀ T k a (price D p q s ^ σ) (shifted p s j) (shifted q s j) := by
  let W := B+8*C*(m':ℝ)
  have ht : Tendsto (fun s : Test w B => s.1.1) (sample l w m' B) l :=
    tendsto_comap.comp (first l w m' B)
  filter_upwards [ht.eventually (u L₀ W),Variation.sample_window hw hm' D p q B,
    Variation.push hp hw hm' D p q B hC,Variation.push hq hw hm' D p q B hC]
    with s hs hwindow hp' hq' hctr j hj T hT
  have hi (i : ℕ) (hi : i ≤ T) : (i:ℝ) ≤ C * (1-log (price D p q s)) :=
    (Nat.cast_le.mpr hi).trans hT
  have hw' := mul_le_mul_of_nonneg_left hwindow hC.le
  have hj' : ((s.1.2.val + j).natAbs:ℝ) + T ≤ W * Meet.window w s.1.1 := by
    have h₁ : ((s.1.2.val + j).natAbs:ℝ) ≤ (s.1.2.val.natAbs:ℝ) + j.natAbs := by
      exact_mod_cast Int.natAbs_add_le s.1.2.val j
    dsimp only [W]
    linarith only [s.1.2.property,h₁,hj,hT,hw']
  have hT' := (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hj'
  refine ⟨fun i => hp.floor s.1.1 (s.1.2.val+j+i),fun i => hq.floor s.1.1 (s.1.2.val+j+i),
    fun i iT => ⟨hp' j hj i (hi i iT.le),hq' j hj i (hi i iT.le)⟩,
    fun i iT => Variation.small hctr hj (hi i iT),?_,?_⟩
  · have hr := hs _ ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hj') T hT'
    simpa only [shifted,Nat.cast_zero,add_zero] using hr
  intro i iT n hn
  have hu : ((s.1.2.val+j+i).natAbs:ℝ) ≤ W * Meet.window w s.1.1 := by
    refine le_trans ?_ hj'
    exact_mod_cast (Int.natAbs_add_le (s.1.2.val+j) (i:ℤ)).trans
      (Nat.add_le_add_left (by rw [Int.natAbs_natCast]; exact iT.le) _)
  exact (hs _ hu T hT').2 0 (by omega) n hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior
