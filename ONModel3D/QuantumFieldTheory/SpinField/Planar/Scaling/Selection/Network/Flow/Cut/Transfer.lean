module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Limit
import Mathlib.Tactic.Positivity

/-! Transfer a strict norm bound to a family of real Hilbert spaces using only marked observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut

open Filter
open scoped InnerProductSpace

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r q : ℝ}

omit [NormedSpace ℝ E] in
theorem Decay.mono {x : ℕ → E} (h : Decay r x) (hr : 0 ≤ r) (hq : r ≤ q) : Decay q x := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun n => (h n).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hr hq n) hC)⟩

namespace Feedback

/-- The diagonal and the two mixed marked readings decay on a dense
family. The constants for different words can be unrelated. -/
def Endpoints {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a : Feedback H X) (r : ℝ) : Prop :=
  ∃ s : Set H, Dense s ∧ ∀ x ∈ s, Decay r (a.initial x) ∧
    (Decay r fun n => ⟪x,(a.S^n) x⟫_ℝ) ∧ Decay r (a.edge (innerSL ℝ x))

theorem Endpoints.tested {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a : Feedback H X} (h : a.Endpoints r) (hr : 0 < r) (hq : r < q) :
    ∃ s : Set H, Dense s ∧ a.Tested q s := by
  obtain ⟨s,hd,h⟩ := h
  refine ⟨s,hd,fun x hx => ?_⟩
  obtain ⟨hi,hx',he⟩ := h x hx
  exact ⟨hi.mono hr.le hq.le,hx'.mono hr.le hq.le,he.controlled hr hq⟩

variable {I : Type*} {l : Filter I} {H : I → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]

theorem eventually_norm_le (a : Feedback E X) (b : ∀ i, Feedback (H i) X)
    (hr : 0 < r) (hq : r < q) (ha : ‖a.full‖ < q)
    (hk : Approaches l r (fun i => (b i).kernel) a.kernel)
    (hs : ∀ᶠ i in l, Symmetric (b i).full) (he : ∀ᶠ i in l, (b i).Endpoints r) :
    ∀ᶠ i in l, ‖(b i).full‖ ≤ q := by
  obtain ⟨δ,hδ,hb⟩ := a.transfer (hr.trans hq) ha
  filter_upwards [hk.small hr hq hδ,hs,he] with i hi h₁ h₂
  obtain ⟨s,hd,ht⟩ := h₂.tested hr hq
  exact hb (b i) hi h₁ s hd ht

end Feedback

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut
end
