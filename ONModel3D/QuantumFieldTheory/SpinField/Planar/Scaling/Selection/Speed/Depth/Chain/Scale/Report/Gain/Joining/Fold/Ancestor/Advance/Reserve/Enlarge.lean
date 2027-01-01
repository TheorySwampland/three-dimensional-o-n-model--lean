module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Reserve.Segment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Reserve.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Enlarge one propagation estimate after the weight and conditional exponents have been fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Reserve

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open Reference
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine le_combine extract)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Taylor (table)
open Marginal
open Update (Layers)
open Real (exp)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Posterior (crop)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m M n k r J t : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {q : ℕ → Letters A} {hq : ∀ i S x, 0 < entries (q i) S x}
    {H : ℕ → ℕ → Layers A} {B D c δ : ℝ}
    {G : ℕ → Word A M → Direction}

variable {Z : ℕ → (Word A M → Direction) → ℝ}

local notation "μ" => fun i => table (q i) (hq i) (box M)
local notation "s₀" => order k r 0
local notation "s₁" => 2*(2*s₀)
local notation "s₂" => 2*(2*s₁)

theorem Propagation.enlarge {hn : n ≤ M} (h : Propagation hc hq H k r J t n hn B δ Z)
    {B' δ' : ℝ} (hb : 0 ≤ B') (hd : 0 ≤ δ) (hB : B ≤ B') (hδ : δ ≤ δ') :
    Propagation hc hq H k r J t n hn B' δ' Z := by
  intro G g₀ U hU hinit hG he
  obtain ⟨ht,⟨v,hv⟩,hx,hr⟩ := h G g₀ U hU hinit hG he
  have h₁ := mul_le_mul_of_nonneg_right hB hU.le
  have h₂ := mul_le_mul h₁ hδ hd (mul_nonneg hb hU.le)
  refine ⟨fun i hi => (ht i hi).mono h₁,⟨v,hv.mono h₂⟩,?_,fun i hi => (hr i hi).trans h₂⟩
  intro i hi
  obtain ⟨g,hg,hf⟩ := hx i hi
  exact ⟨g,hg.mono h₁,hf.mono h₂⟩

theorem budget {C₁ C₂ C₃ C₄ C₅ γ : ℝ} {a₁ a₂ a₃ a₄ a₅ : ℕ}
    (h₁ : 1 ≤ C₁) (h₂ : 1 ≤ C₂) (h₃ : 1 ≤ C₃) (h₄ : 1 ≤ C₄) (h₅ : 1 ≤ C₅) :
    ∃ C ≥ (1:ℝ), ∃ a : ℕ, ∀ M t : ℕ,
      let B := price C γ a M t
      price C₁ γ a₁ M t ≤ B ∧ price C₂ γ a₂ M t ≤ B ∧ price C₃ γ a₃ M t ≤ B ∧
      price C₄ γ a₄ M t ≤ B ∧ price C₅ γ a₅ M t ≤ B := by
  let C := max C₁ (max C₂ (max C₃ (max C₄ C₅)))
  let a := max a₁ (max a₂ (max a₃ (max a₄ a₅)))
  refine ⟨C,h₁.trans (le_max_left ..),a,fun M t => ?_⟩
  refine ⟨price_mono (zero_le_one.trans h₁) ?_ ?_ M t,
    price_mono (zero_le_one.trans h₂) ?_ ?_ M t,price_mono (zero_le_one.trans h₃) ?_ ?_ M t,
    price_mono (zero_le_one.trans h₄) ?_ ?_ M t,price_mono (zero_le_one.trans h₅) ?_ ?_ M t⟩
  all_goals simp [C,a,le_max_iff]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Reserve
end
