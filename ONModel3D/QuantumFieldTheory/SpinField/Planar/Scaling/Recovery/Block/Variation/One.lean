module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Variation.Forecast
import Mathlib.Tactic.Linarith

/-! A first-coordinate prediction bound and a variable finite alphabet
at the opposite end suffice for an integrated density comparison. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Variation

open MeasureTheory Filter
open Compact (Approx Joint)

variable {Ω : Type} {mA mB : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {K : Ω × Ω → ℝ}
    {I : Type} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {u : Ω → I} {η ε : ℝ} {n : ℕ}

omit [IsFiniteMeasure μ] in
theorem error_triangle {G R : Ω × Ω → ℝ} (hk : Integrable K (μ.prod μ))
    (hg : Integrable G (μ.prod μ)) (hr : Integrable R (μ.prod μ)) :
    (∫ q, |K q - R q| ∂μ.prod μ) ≤
      (∫ q, |K q - G q| ∂μ.prod μ) + ∫ q, |G q - R q| ∂μ.prod μ := by
  have hf : Integrable (fun q => |K q - G q|) (μ.prod μ) := (hk.sub hg).abs
  have ht : Integrable (fun q => |G q - R q|) (μ.prod μ) := (hg.sub hr).abs
  rw [← integral_add hf ht]
  exact integral_mono (hk.sub hr).abs (hf.add ht) (fun _ => abs_sub_le _ _ _)

theorem one (ha : mA ≤ m) (hb : mB ≤ m) (h : Joint μ mA mB K)
    (hu : Measurable u) (hp : Predict μ mA mB u η) (hap : Approx μ mB K n ε) :
    (∫ q, |K q - project μ u K q| ∂μ.prod μ) ≤ 4 * ε + 2 * n * η := by
  obtain ⟨f,hf,g,hg,he⟩ := hap
  let G (q : Ω × Ω) := g (f q.2) q.1
  let R (q : Ω × Ω) := average μ u (flag (cell f (f q.2))) q.1 / μ.real (cell f (f q.2))
  have hm : Measurable f := hf.mono hb le_rfl
  have hi : Integrable G (μ.prod μ) := integrable_code hm hg
  have hr : Integrable R (μ.prod μ) :=
    integrable_code hm (g := fun j x => average μ u (flag (cell f j)) x / μ.real (cell f j))
      (fun _ => (integrable_average μ hu _).div_const _)
  have hc : ∀ x z y, u x = u z → R (x,y) = R (z,y) := by
    intro x z y hx
    simp only [R,average,hx]
  have ht : (∫ q, |G q - R q| ∂μ.prod μ) ≤ (∫ q, |K q - G q| ∂μ.prod μ) + n * η :=
    forecast ha hb h hu hp hf hg
  have hh := (error_triangle h.integrable hi hr).trans (add_le_add he
    (ht.trans (add_le_add he le_rfl)))
  refine (project_error hu h.integrable hr hc).trans ?_
  linarith only [hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Variation
