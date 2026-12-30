module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Mix.Pair
import Mathlib.Tactic.Linarith

/-! The two decompositions can be compared on an arbitrary algebra
with internal matrix approximations. Their label contributions cancel
up to the difference of two increasing readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Mix

open Filter MeasureTheory Set
open Level.Relative
open Read.Mix (direction norm_direction direction_unit direction_smul direction_tendsto expect_smul)
open Corner.Linear (cost FiniteAt Supported Recovers relative_spectral direction_read recovers)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open UniqueCFT.Entropy.Kosaki (integrand)
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N A B F P Q Z : VonNeumannAlgebra H} {x y z u v Ω : H} {p q s t : ℝ}

theorem Together.balance (h : Together M x y u v) (hm : Approximable M) (hΩ : ‖Ω‖ = 1)
    (hx : Admissible M x Ω) (hy : Admissible M y Ω)
    (hu : Admissible M u Ω) (hv : Admissible M v Ω) :
    reading M x Ω + reading M y Ω - label M x y =
      reading M u Ω + reading M v Ω - label M u v := by
  obtain ⟨S,hs⟩ := hm
  have ha := reading_tendsto hx hΩ (recovers hs _ _)
  have hb := reading_tendsto hy hΩ (recovers hs _ _)
  have hc := reading_tendsto hu hΩ (recovers hs _ _)
  have hd := reading_tendsto hv hΩ (recovers hs _ _)
  refine tendsto_nhds_unique_of_eventuallyEq ((ha.add hb).sub (label_tendsto hs x y))
    ((hc.add hd).sub (label_tendsto hs u v)) ?_
  exact Eventually.of_forall fun n => (h.mono (hs.subset n)).finite (hs.factor n)
    (hx.support.mono (hs.subset n)) (hy.support.mono (hs.subset n))

theorem Together.gain (h : Together M x y u v) (hm : Approximable M) (hn : Approximable N)
    (hle : N ≤ M) (hΩ : ‖Ω‖ = 1) (hx : Admissible M x Ω) (hy : Admissible M y Ω)
    (hu : Admissible M u Ω) (hv : Admissible M v Ω) :
    reading M x Ω - reading N x Ω ≤
      (reading M u Ω - reading N u Ω) + (reading M v Ω - reading N v Ω) +
        (label M x y - label N x y) := by
  have h₁ := h.balance hm hΩ hx hy hu hv
  have h₂ := (h.mono hle).balance hn hΩ (hx.mono hΩ hle) (hy.mono hΩ hle)
    (hu.mono hΩ hle) (hv.mono hΩ hle)
  linarith only [h₁,h₂,label_mono hle u v,reading_mono hy hΩ hle]

theorem Together.flip (h : Together M x y u v) : Together M u v x y :=
  fun a ha => (h a ha).symm

/-- A convenient control quantity for sums of unnormalised vectors. -/
def budget (M : VonNeumannAlgebra H) (x Ω : H) : ℝ := reading M x Ω + ‖x‖^2

theorem budget_add (hm : Approximable M) (hΩ : ‖Ω‖ = 1)
    (hx : Admissible M x Ω) (hy : Admissible M y Ω)
    (ha : Admissible M (x+y) Ω) (hs : Admissible M (x-y) Ω) :
    budget M (x+y) Ω ≤ 6 * (budget M x Ω + budget M y Ω) := by
  have he : Together M (x+y) (x-y) ((Real.sqrt 2:ℂ) • x) ((Real.sqrt 2:ℂ) • y) :=
    fun a _ => Read.Mix.pair_sum _ _ a
  have hr := Real.sqrt_pos.mpr (show (0:ℝ) < 2 from two_pos)
  have h := he.balance hm hΩ ha hs (hx.smul hr) (hy.smul hr)
  rw [reading_smul _ _ _ hr,reading_smul _ _ _ hr,Real.sq_sqrt zero_le_two] at h
  unfold budget
  linarith only [h,(label_bound M (x+y) (x-y)).2,
    (label_bound M ((Real.sqrt 2:ℂ) • x) ((Real.sqrt 2:ℂ) • y)).1,
    reading_nonneg M (x-y) hΩ,reading_nonneg M x hΩ,reading_nonneg M y hΩ,
    two_mul_le_add_sq ‖x+y‖ ‖x-y‖,parallelogram_law_with_norm (𝕜 := ℂ) x y,sq_nonneg ‖x-y‖]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Mix
