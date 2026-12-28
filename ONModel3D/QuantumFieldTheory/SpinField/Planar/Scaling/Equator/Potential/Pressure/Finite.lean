module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Pressure.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Extraction

/-! Transfer from a finite pressure reading on an extracted realization
to the entire physical experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {K : Set X} {P : X}
  {E : Experiment K} {T : ℝ} {n : ℕ} {b : ℕ → ℝ}
  {V : ℕ → ℝ → ℝ → ℝ} {t : ℕ → ℝ} {A : Shoulder} {v f : ℝ → ℝ} {C : ℝ}

namespace Pressure

private theorem nonempty : contacts.NeBot := by
  apply (frequently_true_iff_neBot contacts).mp
  rw [frequently_curry_iff]
  apply Eventually.frequently
  refine .of_forall fun _ => ?_
  rw [frequently_curry_iff]
  exact Eventually.frequently (.of_forall fun _ =>
    Eventually.frequently (.of_forall fun _ => trivial))

private def select (σ : ℕ → ℕ) (z : ℝ × ℕ × ℕ) := (z.1, z.2.1, σ z.2.2)

private theorem select_limit {σ : ℕ → ℕ} (hs : Tendsto σ atTop atTop) :
    Tendsto (select σ) contacts contacts := by
  intro s hh
  exact eventually_curry_iff.mpr ((eventually_curry_iff.mp hh).mono fun _ h =>
    (reindex hs).eventually h)

/-- A single further extraction where the two-radius limit exists
excludes escape to minus infinity on the entire contact experiment. -/
theorem finite (H : Pressure E P T n) (hT : 0 < T)
    {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (hv : ∀ k, Measurable (Function.uncurry (V k))) (hf : Trace f v C)
    (hr : Reads V (t ∘ σ) f)
    (he : Tendsto (fun z => H.read b z - tested (A.motion V t v z.2) T n) contacts (𝓝 0)) :
    ∃ L : ℝ, ∃ᶠ z in contacts, L ≤ H.read b z := by
  have hm : Tendsto (fun z : ℝ × ℕ × ℕ =>
      tested (A.motion V t v (select σ z).2) T n) contacts
      (𝓝 (tested (A.delay.signal f v) T n)) :=
    (A.motion_limit hf hr hv hT n).comp (tendsto_snd.mono_left curry_le_prod)
  have hq : Tendsto (fun z => H.read b (select σ z)) contacts (𝓝 (tested (A.delay.signal f v) T n)) := by
    simpa only [Function.comp_apply, sub_add_cancel, zero_add] using (he.comp (select_limit hσ)).add hm
  have : contacts.NeBot := nonempty
  refine ⟨tested (A.delay.signal f v) T n - 1, ?_⟩
  intro hn
  obtain ⟨_, hl, hh⟩ := ((hq.eventually_const_le (sub_one_lt _)).and
    ((select_limit hσ).eventually hn)).exists
  exact hh hl

/-- The two contact measurements agree to first order in the angle ratio,
up to a further error vanishing at every fixed sufficiently small ratio. -/
def Agreement (E : Experiment K) (A : Shoulder) (V : ℕ → ℝ → ℝ → ℝ)
    (b t : ℕ → ℝ) (P : X) (v : ℝ → ℝ) : Prop :=
  ∀ T > 0, ∀ n, ∃ (H : Pressure E P T n) (B : ℝ) (e : ℝ × ℕ × ℕ → ℝ),
    (∀ᶠ r in 𝓝[>] (0 : ℝ), Tendsto (fun z => e (r, z)) angles (𝓝 0)) ∧
    ∀ᶠ z in contacts, |H.read b z - tested (A.motion V t v z.2) T n| ≤ B * z.1 + e z

theorem Agreement.contact (h : Agreement E A V b t P v) (hb : Tendsto b atTop (𝓝[>] 0))
    {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (hv : ∀ k, Measurable (Function.uncurry (V k))) (hf : Trace f v C)
    (hr : Reads V (t ∘ σ) f) : Contact E A V t P v := by
  constructor
  intro T hT n
  obtain ⟨H, B, e, he, hbound⟩ := h T hT n
  have ht := contact_error (R := H.read b) (g := fun z => tested (A.motion V t v z) T n)
    B he hbound
  exact ⟨H.read b, H.upper hb, H.lower hb (H.finite hT hσ hv hf hr ht), ht⟩

end Pressure

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
