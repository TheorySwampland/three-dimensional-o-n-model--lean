module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas.Identity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas.Expansion

/-! Removing the scalar gas.

The hypotheses use the sum at one root cell and the size of its
neighborhood. The resulting scalar pressure is controlled by the total
number of cells. All retained products can be evaluated by a single
linear functional, with scalar corrections attached only to connected
clusters meeting their support. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas

open Real Finset
open scoped Classical

variable {I X : Type*} {G : Gas I} {s : Finset I}

theorem Small.mono {𝕜 𝕜' : Type*} [NormedField 𝕜] [NormedField 𝕜']
    {a : I → 𝕜} {b : I → 𝕜'} {w : I → ℝ} (h : G.Small a w s)
    (hb : ∀ i ∈ s, ‖b i‖ ≤ ‖a i‖) : G.Small b w s :=
  ⟨h.nonneg,fun i hi => (mul_le_mul_of_nonneg_right (hb i hi) (exp_pos _).le).trans
    (h.local_bound i hi)⟩

/-- A real or complex closed polydisc of scalar activities is
zero-free, simultaneously for every restricted set of objects. -/
theorem Small.zero_free {𝕜 𝕜' : Type*} [NormedField 𝕜] [NormedField 𝕜']
    {a : I → 𝕜} {b : I → 𝕜'} {w : I → ℝ} (h : G.Small a w s)
    (hb : ∀ i ∈ s, ‖b i‖ ≤ ‖a i‖) {t : Finset I} (ht : t ⊆ s) :
    G.partition b t ≠ 0 :=
  ((h.mono hb).restrict ht).nonzero

/-- Exact pressure identity and volume bound for a finite layer. -/
theorem clear {A E : Type*} [CommRing A] [Algebra ℝ A] [AddCommMonoid E] [Module ℝ E]
    (U : I → Finset X) (N : X → Finset X) (cells : Finset X)
    (a : I → ℝ) (V : I → A) (φ : A →ₗ[ℝ] E) {α B : ℝ}
    (ha : ∀ i ∈ s, ∃ x ∈ cells, x ∈ U i)
    (hc : ∀ i ∈ s, ∀ j ∈ s, G.clash i j → ∃ x ∈ U i, ∃ y ∈ N x, y ∈ U j)
    (hn : ∀ x, (N x).card * B ≤ α)
    (hr : ∀ x, ∑ i ∈ s with x ∈ U i, weighted U a α i ≤ B) :
    |G.pressure a s| ≤ cells.card * B ∧
    φ (G.partition V s) = exp (G.pressure a s) •
      ∑ b ∈ G.families s, ∑ q ∈ (G.marked s b).powerset,
        (∏ f ∈ q, G.adjustment a f) • φ (∏ i ∈ b, (V i - algebraMap ℝ A (a i))) := by
  have h := rooted U N hc hn hr
  exact ⟨h.norm_pressure.trans
    (volume (weight_nonneg _ _ _) s cells U ha fun x _ => hr x),h.evaluate V φ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas
