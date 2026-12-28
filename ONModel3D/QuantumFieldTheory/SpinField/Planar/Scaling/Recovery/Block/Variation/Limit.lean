module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Variation.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! First choose the accuracy of the variable alphabet, then the
prediction tolerance. Both choices precede the refinement of the
permanent records, and finally the lattice index tends to infinity. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Variation

open MeasureTheory Filter
open Compact (Approx Joint)

variable {Ω : Type} {A B : ℕ → MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {K : ℕ → Ω × Ω → ℝ}
    {I J : ℕ → Type} [∀ j, Fintype (I j)] [∀ j, MeasurableSpace (I j)]
    [∀ j, MeasurableSingletonClass (I j)] {u : ∀ j, ℕ → Ω → I j}

theorem estimate (ha : ∀ᶠ i in atTop, A i ≤ m) (hb : ∀ᶠ i in atTop, B i ≤ m)
    (hk : ∀ᶠ i in atTop, Joint μ (A i) (B i) (K i))
    (hu : ∀ᶠ j in atTop, ∀ᶠ i in atTop, Measurable (u j i))
    (hp : ∀ η > 0, ∀ᶠ j in atTop, ∀ᶠ i in atTop, Predict μ (A i) (B i) (u j i) η)
    (hap : ∀ δ > 0, ∃ n, ∀ᶠ i in atTop, Approx μ (B i) (K i) n δ) :
    ∀ ε > 0, ∀ᶠ j in atTop, ∀ᶠ i in atTop,
      (∫ q, |K i q - project μ (u j i) (K i) q| ∂μ.prod μ) < ε := by
  intro ε he
  obtain ⟨n,hn⟩ := hap (ε/8) (by positivity)
  let η := ε / (8 * (n + 1))
  have hη : 0 < η := by unfold η; positivity
  have hz : η * (8 * (n + 1)) = ε := div_mul_cancel₀ _ (by positivity)
  filter_upwards [hu,hp η hη] with j hj hpj
  filter_upwards [ha,hb,hk,hj,hpj,hn] with i hai hbi hki hui hpi hni
  refine (one hai hbi hki hui hpi hni).trans_lt ?_
  linarith only [hz,he,hη]

variable [∀ j, Fintype (J j)] [∀ j, MeasurableSpace (J j)]
    [∀ j, MeasurableSingletonClass (J j)] {v : ∀ j, ℕ → Ω → J j}

theorem paired (ha : ∀ᶠ i in atTop, A i ≤ m) (hb : ∀ᶠ i in atTop, B i ≤ m)
    (hk : ∀ᶠ i in atTop, Joint μ (A i) (B i) (K i))
    (hu : ∀ᶠ j in atTop, ∀ᶠ i in atTop, Measurable[A i] (u j i))
    (hv : ∀ᶠ j in atTop, ∀ᶠ i in atTop, Measurable[B i] (v j i))
    (hp : ∀ η > 0, ∀ᶠ j in atTop, ∀ᶠ i in atTop, Predict μ (A i) (B i) (u j i) η)
    (hq : ∀ η > 0, ∀ᶠ j in atTop, ∀ᶠ i in atTop, Predict μ (B i) (A i) (v j i) η)
    (hap : ∀ δ > 0, ∃ n, ∀ᶠ i in atTop, Approx μ (B i) (K i) n δ)
    (haq : ∀ δ > 0, ∃ n, ∀ᶠ i in atTop, Approx μ (A i) (K i ∘ Prod.swap) n δ) :
    ∀ ε > 0, ∀ᶠ j in atTop, ∀ᶠ i in atTop,
      (∫ q, |K i q - table μ (u j i) (v j i) q| ∂μ.prod μ) < ε := by
  intro ε he
  have hm := hu.mono fun _ hj => (hj.and ha).mono fun _ h => h.1.mono h.2 le_rfl
  have hn := hv.mono fun _ hj => (hj.and hb).mono fun _ h => h.1.mono h.2 le_rfl
  have hr := estimate ha hb hk hm hp hap (ε/2) (half_pos he)
  have hs := estimate hb ha (hk.mono fun _ h => swapped h) hn hq haq (ε/2) (half_pos he)
  filter_upwards [hu,hv,hr,hs] with j huj hvj hrj hsj
  filter_upwards [ha,hb,hk,huj,hvj,hrj,hsj] with i hai hbi hki hui hvi hri hsi
  refine (both hai hbi hki hui hvi).trans_lt ?_
  simpa only [add_halves] using add_lt_add hri hsi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Variation
