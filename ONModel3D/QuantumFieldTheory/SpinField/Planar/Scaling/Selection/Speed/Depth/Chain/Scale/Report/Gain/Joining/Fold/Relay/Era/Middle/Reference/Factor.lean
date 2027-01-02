module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Gauge.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Gram.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen.Primitive
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! All one-step gauge readings have a common constant bound at order zero and arbitrarily small exponential growth at any fixed order. -/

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

open Meet.Trajectory (Growth mild_sum)
variable {D : ℤ → Family ℕ X ℝ}

theorem clock_bound (hw : PositiveScale l w) (hg : Growth l (fun s a => D a s))
    (k : ℕ) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in l, ∀ a : ℤ, |(a:ℝ)| ≤ B * window w s →
      ∑ i ∈ range (k+1), ‖D a s i‖ ≤ exp (ε * window w s) := by
  have h := mild_sum (z := fun i s a => ‖D a s i‖) (S := range (k+1))
    (fun i _ => (hg i).norm)
  have hB : 0 < |B| + 1 := by positivity
  obtain ⟨C,hC,hp⟩ := h (ε/2 / (|B|+1)) (by positivity)
  filter_upwards [hp,hw.large,Shift.Gram.spend hw (half_pos hε) C] with s hs hu ht a ha
  refine (Real.le_norm_self _).trans ((hs a).trans ?_)
  rw [Green.discount,Nat.cast_natAbs,Int.cast_abs]
  have hw' := zero_le_one.trans hu
  have hl : ε/2 / (|B|+1) * |(a:ℝ)| ≤ ε/2 * window w s := by
    refine (mul_le_mul_of_nonneg_left (ha.trans (mul_le_mul_of_nonneg_right
      ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one)) hw')) (by positivity)).trans_eq ?_
    rw [← mul_assoc,div_mul_cancel₀ _ hB.ne']
  exact (mul_le_mul ht (Real.exp_le_exp.mpr hl) (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add]; congr 1; ring)

def Factors (l : Filter ℕ) (w : ℕ → ℝ) (o : F.Tables) (u : Wide)
    (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))) (q : Family ℕ X (Table.Map F.Tone))
    (m k : ℕ) (B G : ℝ) : Prop :=
  ∀ᶠ s in l, ∀ n ≥ k, ∀ x : X, ‖x‖ ≤ 1 → ∀ a : ℤ, |(a:ℝ)| ≤ B * window w s →
    |coeff 0 (Ratio.factor o u R q s n x a m)| ≤ G ∧
      testNorm k 1 (Ratio.factor o u R q s n x a m) ≤ exp (window w s)

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r : ℕ} {N : Tuning κ} {V : Flow.Family → ℝ}
    (H : F.Solvable ι N r o V)
    (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hm : ∀ k, Lag.Clock.Motion l w J k R d v) (hf : Period.Forward l w J R v)
    (hp : BoundedCoeff l q) (ht : Move.Translates l w d q (fun s => q (s+1)))
    (ho : Tendsto (fun s => origin (q s)) l (𝓝 (F.slice o u.width)))

include H hw hJ hm hf hp ht ho in
theorem factors (h₁ : V (F.gaugePair m 1) ≠ 0) (k : ℕ) (B : ℝ) :
    ∃ G ≥ (1:ℝ), Factors l w o u R q m k B G := by
  obtain ⟨D,_,_,_,hD,h₀,ht⟩ := Shift.Gauge.single H u m hw hJ hm hf hp ht ho h₁
  let y := V (F.gaugePair m 0) / V (F.gaugePair m 1)
  have hz : ∀ᶠ z : ℕ × ℤ in l ×ˢ ⊤, ‖origin (D z.2 z.1)‖ < ‖y‖ + 1 :=
    h₀.norm.eventually (gt_mem_nhds (lt_add_one ‖y‖))
  obtain ⟨p,hp₀,t,ht₀,hp'⟩ := eventually_prod_iff.mp hz
  refine ⟨‖y‖+1,le_add_of_nonneg_left (norm_nonneg _),?_⟩
  filter_upwards [ht B,hp₀,clock_bound (D := D) hw (hD.growth hw) k B one_pos]
    with s hs h hprice n hn x hx a ha
  constructor
  · rw [← hs n 0 (Nat.zero_le _) x a ha]
    have he : (fun _ : Fin 0 => x) = (fun _ => (0:X)) := Subsingleton.elim _ _
    rw [he]
    exact (hp' h (eventually_top.mp ht₀ a)).le
  have ht := hprice a ha
  rw [one_mul] at ht
  rw [Screen.norm_sum]
  refine le_trans (sum_le_sum fun i hi => ?_) ht
  rw [← hs n i ((mem_range_succ_iff.mp hi).trans hn) x a ha]
  refine ((D a s i).le_opNorm _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _)
    (prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Reference
end
