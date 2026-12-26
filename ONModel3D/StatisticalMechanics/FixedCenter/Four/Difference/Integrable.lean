module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Difference.Compact
import Mathlib.Tactic.Ring

/-! On the truncated law both drift and count cost are integrable.
Measurability at vanishing radii is handled by the positive extension. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Difference.Window

open Four.Stream MeasureTheory
open Leaf (Side)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {ν : Measure (Snapshot N V E)} [IsFiniteMeasure ν] {K R s b : ℝ}
  (w : Window b K R) (G : Graph N V E) (a : E → ℝ)
  (hs : s ∈ Ito.slab b) (hq : ∀ᵐ ω ∂ν, Flow.Bounded K ω.1)
  (hx : ∀ᵐ ω ∂ν, ∀ j, |ω.2 j| ≤ R)

include w hs hq hx

omit [Fintype V] [Fintype E] [IsFiniteMeasure ν] [DecidableEq V] [DecidableEq E] in
theorem box_ae : ∀ᵐ ω ∂ν, ∀ i, G.T ω.1 s ω.2 true i ∈ Set.Icc (1/2:ℝ) 2 := by
  filter_upwards [hq,hx] with ω hq' hx' using w.box G hs hq' hx'

theorem integrable_cost (i : Side E) : Integrable (fun ω => cost G a b s ω i) ν := by
  have hu := continuous_terminal G a (w.pos hs) i
  refine (integrable_profile G (s := s) w.hK w.hR hq hx
    (hu.mul (hu.min (continuous_const (y := b⁻¹))))).congr ?_
  filter_upwards [w.box_ae G hs hq hx] with ω hT
  rw [Pi.mul_apply, terminal_record G a hT, cost]

theorem integrable_loss (i : Side E) :
    Integrable (fun ω => Flow.loss G a ω.1 s ω.2 i) ν := by
  have hu := continuous_terminal G a (w.pos hs) i
  have hv := continuous_central G a (w.pos hs) i
  have hr : Continuous (fun p : Profile N V E => size p i) :=
    (continuous_apply _).comp continuous_size
  have hc : Continuous (fun p =>
      ((terminal G a s p i)^2 - (central G a s p i)^2)/(2 * (size p i)^2)) :=
    ((hu.pow 2).sub (hv.pow 2)).div (continuous_const.mul (hr.pow 2))
      (fun p => mul_ne_zero two_ne_zero (pow_ne_zero _ (size_pos p i).ne'))
  refine (integrable_profile G (s := s) w.hK w.hR hq hx hc).congr ?_
  filter_upwards [w.box_ae G hs hq hx] with ω hT
  rw [terminal_record G a hT, central_record G a hT, size_record G hT]
  rfl

theorem integrable_deviation (i : Side E) :
    Integrable (fun ω => Flow.deviation G a ω.1 s ω.2 i) ν := by
  have ht := w.box_ae G hs hq hx
  have h (k : Bool) {F : Profile N V E → ℝ} (hf : Continuous F) :
      Integrable (fun ω => signal G s k ω i *
        (F (View.record G s ω) / (size (View.record G s ω) i)^2)) ν :=
    integrable_signal_mul G w.hK w.hR (w.pos hs) hq hx ht k i
      (hf.div (((continuous_apply _).comp continuous_size).pow 2)
        (fun p => pow_ne_zero _ (size_pos p i).ne'))
  refine ((h true (continuous_terminal G a (w.pos hs) i)).sub
    (h false (continuous_central G a (w.pos hs) i))).congr ?_
  filter_upwards [ht] with ω hT
  rw [Pi.sub_apply]
  rw [terminal_record G a hT, central_record G a hT, size_record G hT, deviation_eq]
  ring

theorem integrable :
    Integrable (fun ω => Flow.rate G a ω.1 s ω.2) ν ∧
    Integrable (fun ω => ∑ i, cost G a b s ω i) ν :=
  ⟨(integrable_finsetSum _ (fun i _ => w.integrable_loss G a hs hq hx i)).fun_neg.fun_add
    (integrable_finsetSum _ (fun i _ => w.integrable_deviation G a hs hq hx i)),
    integrable_finsetSum _ (fun i _ => w.integrable_cost G a hs hq hx i)⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Difference.Window
end
