module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Reduction
import Mathlib.Tactic.Positivity

/-! The loss can be chosen before the test, its translation, the
precision exponent and any layer moving within the visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset

open Filter Finset Reference
open Meet.Reading (positive)
open Integrability (Allowed Fine Reliable)
open Translate (place)
open Real (exp)
open scoped Classical

local notation "τ" => StatisticalMechanics.move

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {S L : ℕ → ℕ} {Z : ℕ → Letters A}
    {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}


def Sample (l : Filter ℕ) (L : ℕ → ℕ) (Z : ℕ → Letters A)
    (χ : ∀ s, ℕ → X → Reverse.Row A (S s)) (n u : ℕ) : Prop :=
  ∀ t B : ℕ, ∀ δ > (0:ℝ), ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 →
    Reduced (Z s) t u B (L s) (gain δ (L s)) (χ s n x)

omit [Nonempty A] [NormedSpace ℝ X] in
theorem Located.sample (h : Located l L Z χ) (n : ℕ) :
    ∃ w : ℕ, Sample l L Z χ n w := by
  obtain ⟨b,hb⟩ := h.reliable n
  obtain ⟨u,hu⟩ := h.local_bound n
  refine ⟨max u (b+1),fun t B δ hδ => ?_⟩
  obtain ⟨k,d,C,hC,hb⟩ := hb (t+1)
  obtain ⟨j,_,hu⟩ := hu t
  let H := max B (d*B)
  filter_upwards [hb,hu H δ hδ,h.top.eventually (gain_constant (C*2^d) hδ)] with s hs ht he x hx
  exact reduce (h.positive s) (h.fixed s) hC (hs x hx) (ht x hx) (le_max_left ..)
    (le_max_right ..) he

omit [Nonempty A] [NormedSpace ℝ X] in
theorem Located.uniform (h : Located l L Z χ) (n : ℕ) :
    ∃ w : ℕ, ∀ j ≤ n, Sample l L Z χ j w := by
  choose u hu using h.sample
  refine ⟨(range (n+1)).sup u,fun j hj t B δ hδ => ?_⟩
  filter_upwards [hu j t B δ hδ] with s hs x hx
  exact (hs x hx).mono (le_sup (f := u) (mem_range.mpr (Nat.lt_succ_of_le hj)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset
end
