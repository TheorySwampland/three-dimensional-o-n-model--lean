module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Array

/-! The moving inverse used in the analytic equation samples to
the inverse used in the marked panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change

open Filter Letter.Period Letter.Period.Magnetic.Germ
open Mark (Trace Bridge panel gram)
open Slot.Grid (vector block sample_block)
open scoped Classical Topology

def weightedPanel {κ R : Type} [CommRing R] [Algebra ℝ R]
    (a : Mark.Chain κ R (Mark.Space R)) (γ : ℝ) :=
  a.weighted (algebraMap ℝ R γ)

variable {κ ι τ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [DecidableEq ι] [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    (Z : ι → MvPowerSeries ι ℝ) (M : ℕ)
    {F : Frame κ} {o : F.Tables} {u : Wide}
    {x : (ι → ℝ) → Table.Map F.Tone} {N : Tuning κ} {r : ℕ} {V : Family → ℝ}
    (s : F.Solvable τ N r o V)

local notation "Q₀" => Separated.Quotient Z M

omit [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem inverse_read {A B : (ι → ℝ) → (κ → ℝ) →L[ℝ] κ → ℝ}
    (ha : AnalyticAt ℝ A 0) (hb : AnalyticAt ℝ B 0)
    (hi : ∀ᶠ z in 𝓝 0, (A z).comp (B z) = 1) (v : κ → Q₀) :
    block Z M A (block Z M B v) = v := by
  suffices (block Z M A).comp (block Z M B) = 1 from DFunLike.congr_fun this v
  refine Mark.vector_ext (J := Separated.Quotient Z M) (Y := κ → Separated.Quotient Z M) (κ := κ) fun j => ?_
  rw [LinearMap.comp_apply,← sampled_single Z M j,← sample_block Z M hb analyticAt_const,
    ← sample_block Z M ha (analytic_apply hb analyticAt_const)]
  funext i
  apply Slot.Grid.congr
  filter_upwards [hi] with z hz
  exact congrArg (fun T : (κ → ℝ) →L[ℝ] κ → ℝ => T (Pi.single j 1) i) hz

set_option maxHeartbeats 1200000 in
theorem dual_read {L : Mark.Space Q₀ →ₗ[Q₀] Q₀} {D : Module.End Q₀ (κ → Q₀)}
    {hd : ∀ y, gram (J := Separated.Quotient Z M) F L (D y) = y}
    (hp : F.Paid N F.bound) (hx : AnalyticAt ℝ x 0)
    (hx₀ : x 0 = F.slice o u.width)
    (hb : Bridge (J := Separated.Quotient Z M) F L (panel (J := Separated.Quotient Z M) F L D hd) ((Trace.jet Z M).diagram o u x)) :
    block Z M (dual s u ∘ x) = D := by
  have ht := hx.continuousAt.tendsto
  rw [hx₀] at ht
  have hg : block Z M (pairing o u ∘ x) = gram (J := Separated.Quotient Z M) F L :=
    pairing_read (J := Separated.Quotient Z M) o u (Trace.jet Z M) hp hx hx₀ hb
  refine LinearMap.ext fun v => ?_
  have he := inverse_read Z M ((dual_analytic s u).comp_of_eq hx hx₀)
    ((pairing_analytic o u).comp_of_eq hx hx₀) (ht.eventually (dual_near u s)) (D v)
  rw [hg,hd] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change
end
