module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Phase.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Phase.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Window.Power
import Mathlib.Tactic.Positivity

/-! Read a finite relay at the original signed time of every insertion. Both the physical column and its period coordinates have the same chosen precision. -/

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
open Relay.Era (value)
open Real (exp)
variable {l : Filter ℕ} {w : ℕ → ℝ} {b : Book κ} {B : F.Solvable ι N r o V}
    {G : ℕ → ℕ → List Signal.Mark → X → X → Direction}
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {P : Family ℕ X (X →L[ℝ] (ι → ℝ))}

def Levels (b : Book κ) (B : F.Solvable ι N r o V)
    (G : ℕ → ℕ → List Signal.Mark → X → X → Direction)
    (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (P : Family ℕ X (X →L[ℝ] (ι → ℝ))) (data : B.PeriodData)
    (s j k : ℕ) (e : ℝ) : Prop :=
  ∀ x, ‖x‖ ≤ 1 → ∀ y, ‖y‖ ≤ 1 →
  ∀ {Ω : Type} [Fintype Ω] (S : Relay.System Ω κ) (β : ℝ) (r₀ : Spacing) (X₀ : Ω → Direction)
    (n : ℕ) (v : ℤ), r₀.val*F.ratio.val^n = F.period^v*F.period^j →
  ∀ m, m+1 ≤ n → ∀ q ≤ k,
    let t : ℤ := v-((m+1)*F.long:ℕ)
    2*t.natAbs ≤ j →
    (∀ c, |coeff q (S.column β r₀.val X₀ (n-(m+1)) c) -
      Lag.Axis.observable b G s j (Relay.Layout.level F.ratio r₀ (n-(m+1))) c x y q| ≤
      exp (-1*(j:ℝ))) →
    let f := fun c => value S β r₀.val X₀ n (m+1) c q
    let u := column R P t s q (fun _ => x) y
    Estimate B f u e ∧
      ∀ i, |data.project (fun a => ∑ c, B.fold (a,c)*f c) i - data.project u i| ≤ e

theorem Signed.levels (h : Signed l w b B G R P) (hw : PositiveScale l w)
    (data : B.PeriodData) (k M : ℕ) :
    ∀ᶠ D in atTop, ∀ᶠ s in l, Levels b B G R P data s (depth w D s) k (w s^M) := by
  filter_upwards [h k (M+2),Relay.Era.Window.decay hw one_pos (M+2)] with D hD hd
  filter_upwards [hD,hd,hw.pos,Actual.Residual.absorb_nat hw (show M < M+2 by omega)
    (Lag.Axis.fee B+2),Actual.Residual.absorb_nat hw (show M < M+2 by omega)
    (‖data.project‖*(Lag.Axis.fee B+2))] with s hs he hw hf hp
  intro x hx y hy Ω _ S β r₀ X₀ n v hr m hm q hq t ht hc f u
  let j := depth w D s
  let a := ((j:ℤ)+t).toNat
  have ha : (a:ℤ) = j+t := by unfold a; omega
  have hh := hs t ht a ha x hx y hy q hq
  have hb : 0 ≤ (Lag.Axis.fee B+2)*w s^(M+2) :=
    mul_nonneg (add_nonneg (Lag.Axis.fee_nonneg _) zero_le_two) (pow_nonneg hw.le _)
  have h₀ := level F hr hm ha
  have hv : Estimate B f u ((Lag.Axis.fee B+2)*w s^(M+2)) := by
    refine hh.transfer (pow_nonneg hw.le _) (fun c => ?_)
    rw [← h₀]
    exact (hc c).trans he
  refine ⟨hv.mono hf,fun i => (hv.project hb data i).trans ?_⟩
  rwa [← mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Phase
end
