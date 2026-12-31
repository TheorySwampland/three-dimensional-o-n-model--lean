module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Prediction.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Route
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single-generation sweep pays for the true-angle comparison.
The two conditional alarm probabilities are averaged against the
same weighted sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Posterior

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory

open StatisticalMechanics Shield
open Shield.Frontier (Bounded Batch Layout Compare alarm bounded_alarm moment)
open Shield.Raw (Weight Evidence Probe Budget Panel)
open Shield.Tree (Grid Balls expense)
open Shield.Ledger (Register Stamp)
open Shield.March (Zone Band)
local notation "Check" => Stress.Fixed.Gap.Report.Test

variable {X W : Type} {Λ : Finset Site} [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    {w : Weight Λ W} {F F' : Evidence W} {a : Pattern 2 Λ × W → X} {E : ℝ}

def Priced (w : Weight Λ W) (F F' : Evidence W) (a : Pattern 2 Λ × W → X) (E : ℝ) : Prop :=
  ∃ Z : Pattern 2 Λ × W → ℝ, (∃ B, Check Z B) ∧
    (∫ x, Z x ∂w.law) ≤ E ∧ ∀ x, Compare (w.posterior F x) (w.posterior F' x) a (Z x / 2)

variable [IsProbabilityMeasure w.law]

private theorem priced {δ : ℝ} (hδ : 0 ≤ δ) {g : Pattern 2 Λ × W → ℝ}
    (hg : Bounded g) (hm : (∫ x, g x ∂w.law) ≤ δ)
    (hc : ∀ x, Compare (w.posterior F x) (w.posterior F' x) a
      (δ + (∫ y, g y ∂w.posterior F x) + ∫ y, g y ∂w.posterior F' x))
    (hE : 6*δ ≤ E) : Priced w F F' a E := by
  let Z (D : Evidence W) (x : Pattern 2 Λ × W) := ∫ y, g y ∂w.posterior D x
  have hz (D : Evidence W) : Bounded (Z D) := hg.average _
  have he (D : Evidence W) : (∫ x, Z D x ∂w.law) ≤ δ :=
    (hg.invariant _ (w.stationary D)).trans_le hm
  refine ⟨fun x => 2*(δ + Z F x + Z F' x),⟨2*(δ+1+1),?_,?_⟩,?_,?_⟩
  · exact measurable_const.mul ((measurable_const.add (hz F).measurable).add (hz F').measurable)
  · intro x
    rw [abs_of_nonneg (mul_nonneg zero_le_two (add_nonneg
      (add_nonneg hδ ((hz F).lower x)) ((hz F').lower x)))]
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl ((hz F).upper x))
      ((hz F').upper x)) zero_le_two
  · have hi : Integrable (fun x => δ + Z F x) w.law :=
      (integrable_const _).add ((hz F).integrable _)
    rw [integral_const_mul,integral_add hi ((hz F').integrable _),
      integral_add (integrable_const _) ((hz F).integrable _),integral_const,probReal_univ,one_smul]
    linarith only [he F,he F',hE]
  · intro x
    rw [mul_div_cancel_left₀ _ two_ne_zero]
    exact hc x

variable {T Y U : Type} [Fintype T] [MetricSpace Y] {B : Balls T Y} {G : Grid Y}
    {Z : Zone B} {L : Layout T} {m n h : ℕ} {M D ρ α θ q R r l : ℝ}
    [DecidableEq U] {H : ℕ → Stamp Y U} {P : Panel T W} {V : T → Probe Λ W}

theorem price [MeasurableSpace.CountableOrCountablyGenerated (Pattern 2 Λ × W) (Pattern 2 Λ × W)]
    (c : Budget B G m M D ρ α θ q) (b : Band Z L m n h R r l)
    (hr : 0 ≤ R) (hg : Register H B L m D)
    (hx : (H 0).horizon ≤ (H 0).ratio * (((h+1:ℕ):ℝ)*r))
    (hj : ∀ S, Batch L 0 S → moment w.law (Raw.hits V θ) S ≤ q^S.card)
    (hs : ∀ x, Raw.Screen Z L R l P V w F F' x x θ a)
    (he : 6*expense G R r α h ≤ E) : Priced w F F' a E := by
  let d := Raw.census c b hr (Batch L 0)
  have hv (i) : Bounded (Raw.hits V θ i) := (V i).bounded_hit θ
  have hb := bounded_alarm hv d.lists
  have hm := d.probability c.rate hv hj
  exact priced ((integral_nonneg hb.lower).trans hm) hb hm
    (fun x => d.cross c.rate hv ((hs x).outer c b hr hg hx hv)) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Posterior
end
