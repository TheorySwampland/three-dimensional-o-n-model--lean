module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Experiment
import Mathlib.Tactic.Linarith

/-! The loop estimate is taken first in the lattice mesh, then in the
fixed aperture, and finally in the small ratio between the two angles.
One lower test and the finite cap upper estimates suffice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {K : Set X} {P : X}
  {E : Experiment K} {A : Shoulder} {V : ℕ → ℝ → ℝ → ℝ} {t : ℕ → ℝ}
  {C : ℝ} {f v : ℝ → ℝ}

/-- The outer limit sends the ratio of the two angles to zero. -/
abbrev contacts : Filter (ℝ × ℕ × ℕ) := (𝓝[>] (0 : ℝ)).curry angles

/-- The raw half difference of impulse and pressure is compared with
the physical caps, and independently with the corrected angular reading. -/
structure Contact (E : Experiment K) (A : Shoulder) (V : ℕ → ℝ → ℝ → ℝ)
    (t : ℕ → ℝ) (P : X) (v : ℝ → ℝ) : Prop where
  test : ∀ T > 0, ∀ n, ∃ R : ℝ × ℕ × ℕ → ℝ,
    (∀ j, ∀ ε > 0, ∀ᶠ z in contacts, R z ≤ E.reading T n j P + ε) ∧
    (∀ ε > 0, ∃ j, ∃ᶠ z in contacts, E.reading T n j P ≤ R z + ε) ∧
    Tendsto (fun z => R z - tested (A.motion V t v z.2) T n) contacts (𝓝 0)

private theorem cap_limit {q : ℝ} {R : ℝ × ℕ × ℕ → ℝ} {a : ℕ → ℝ}
    (h : Tendsto R contacts (𝓝 q)) (ha : Antitone a)
    (hu : ∀ j, ∀ ε > 0, ∀ᶠ z in contacts, R z ≤ a j + ε)
    (hl : ∀ ε > 0, ∃ j, ∃ᶠ z in contacts, a j ≤ R z + ε) :
    Tendsto a atTop (𝓝 q) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨j, hj⟩ := hl _ (half_pos he)
  have : contacts.NeBot := (frequently_true_iff_neBot contacts).mp (hj.mono fun _ _ => trivial)
  obtain ⟨_, hj', hq⟩ := (hj.and_eventually
    (h.eventually_lt_const (lt_add_of_pos_right _ (half_pos he)))).exists
  filter_upwards [eventually_ge_atTop j] with k hk
  have hle := le_of_tendsto h (hu k _ (half_pos he))
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith only [hle, he], by linarith only [ha hk, hj', hq]⟩

theorem Contact.reports (hc : Contact E A V t P v) (hP : P ∈ K)
    (hv : ∀ k, Measurable (Function.uncurry (V k)))
    (hf : Trace f v C) (hr : Reads V t f) :
    E.Reports A.delay P f v := by
  intro T hT n
  obtain ⟨R, hu, hl, he⟩ := hc.test T hT n
  have hs : Tendsto (fun z : ℝ × ℕ × ℕ => tested (A.motion V t v z.2) T n) contacts
      (𝓝 (tested (A.delay.signal f v) T n)) :=
    (A.motion_limit hf hr hv hT n).comp (tendsto_snd.mono_left curry_le_prod)
  have hR : Tendsto R contacts (𝓝 (tested (A.delay.signal f v) T n)) := by
    simpa only [sub_add_cancel, zero_add] using he.add hs
  refine cap_limit hR ?_ hu hl
  exact fun _ _ hij => div_le_div_of_nonneg_right
    (sub_le_sub le_rfl (E.order P hP T hT n hij)) zero_le_two

/-- A linear contact error in the outer angle ratio and a remainder
vanishing for each fixed ratio suffice for the loop comparison. -/
theorem contact_error {R : ℝ × ℕ × ℕ → ℝ} {g : ℕ × ℕ → ℝ}
    {e : ℝ × ℕ × ℕ → ℝ} (B : ℝ)
    (he : ∀ᶠ r in 𝓝[>] (0 : ℝ), Tendsto (fun z => e (r, z)) angles (𝓝 0))
    (hb : ∀ᶠ z in contacts, |R z - g z.2| ≤ B * z.1 + e z) :
    Tendsto (fun z => R z - g z.2) contacts (𝓝 0) := by
  have hr : Tendsto (fun z : ℝ × ℕ × ℕ => z.1) contacts (𝓝 0) :=
    (tendsto_fst.mono_left curry_le_prod).mono_right nhdsWithin_le_nhds
  have herr : Tendsto e contacts (𝓝 0) := Tendsto.curry (f := fun r z => e (r, z)) he
  have h0 := (hr.const_mul B).add herr
  rw [mul_zero, zero_add] at h0
  exact squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using hb) h0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
