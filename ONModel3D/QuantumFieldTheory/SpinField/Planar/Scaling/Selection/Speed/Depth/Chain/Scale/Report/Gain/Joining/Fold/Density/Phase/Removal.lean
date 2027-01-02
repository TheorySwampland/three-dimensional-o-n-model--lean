module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Phase.Disturbance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Phase.Levels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Restore the original exterior in the convolution. The original measured column bounds the transported one uniformly before the sum over all retained orders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Phase

open Filter Finset Meet Network Selection.Path Selection.Path.Series
open Meet.Resolvent (Sequence)
open Flow.Mark (Book)
open WordJet
open scoped Classical Topology

variable {X ι κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Flow.Frame κ} {N : Flow.Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]


open Critical PowerSeries
open Relay.Era (value recent arm)
open Relay.Era.Middle (Priced Approximation)
open Real (exp)
variable {l : Filter ℕ} {w : ℕ → ℝ} {b : Book κ} {B : F.Solvable ι N r o V}
    {G : ℕ → ℕ → List Signal.Mark → X → X → Direction}
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {P : Family ℕ X (X →L[ℝ] (ι → ℝ))}

open Relay.Era.Middle (phase bound_price)

variable {s k M j : ℕ} {H L : ℝ}

set_option maxHeartbeats 2200000 in
theorem removal (data : B.PeriodData)
    (hd : w s^(M+1) + 4*((k:ℝ)+1)*Fintype.card κ *
      exp (rate F H L * window w s - 1/2*j) ≤ w s^M)
    (hl : Levels b B G R P data s j k 1)
    (ha : Ready w b B G R P H L k (M+1) s j) :
    Restored w b B G R P H L k M s j := by
  intro x hx y hy Ω _ S β r₀ O O' X₀ Y n m v ρ χ σ J hρ hr hm hv he hp hs hb hu M₂ hM hdiff q hq
  have ha₀ := ha x hx y hy S β r₀ O X₀ Y n m v hρ hr hm hv he hp hs hb hu q hq
  have hA : 1 ≤ exp ((H+7)*window w s) := by
    have := hp.room
    have := hp.extent
    exact Real.one_le_exp_iff.mpr (by positivity)
  have ht (i : ℕ) (hi : i < m) (c : κ) (u : ℕ) (hu : u ≤ k) :
      |spread B R P s v x y (i+1) c u| ≤ 2*exp ((H+7)*window w s) := by
    have hi' : i+1 ≤ n := by omega
    have hphase := Relay.Era.Middle.phase (hp.delayed hv) ((Nat.cast_le.mpr (show i+1 ≤ m from hi)).trans hp.length)
    have hz := hl x hx y hy S β r₀ X₀ n v he i hi' u hu hphase
      (fun c => hs _ (show n-(i+1) < n by omega) c u hu)
    have hh : |value S β r₀.val X₀ n (i+1) c u| ≤ exp ((H+7)*window w s) :=
      ((hb k le_rfl).column _ (show n-(i+1) < n by omega) c u hu).trans (bound_price hp.dilated)
    have h₀ : |spread B R P s v x y (i+1) c u - value S β r₀.val X₀ n (i+1) c u| ≤ 1 :=
      (abs_sub_comm ..).trans_le (hz.1.spread c)
    rw [two_mul]
    simpa only [sub_add_cancel] using
      (abs_add_le (spread B R P s v x y (i+1) c u - value S β r₀.val X₀ n (i+1) c u)
        (value S β r₀.val X₀ n (i+1) c u)).trans (add_le_add (h₀.trans hA) hh)
  have hn := disturbance (Real.exp_pos _).le (by positivity) hq hdiff ht
  refine (abs_sub_le _ _ _).trans ((add_le_add ha₀ ?_).trans hd)
  rw [← mul_sub,abs_mul]
  exact (mul_le_mul_of_nonneg_left hn (abs_nonneg _)).trans (price_change hv hp.length hM k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Phase
end
