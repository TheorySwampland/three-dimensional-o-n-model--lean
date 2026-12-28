module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Contact
import Mathlib.Tactic.Linarith

/-! Two orders of taking the truncated pressure to the physical cap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

/-- One test function on one field column. The fixed cap is sent to
the mesh limit before the short arc is shrunk. In the estimate for
the central part of the arc the order of the two angles is reversed. -/
structure Pressure {X : Type*} [TopologicalSpace X] {K : Set X}
    (E : Experiment K) (P : X) (T : ℝ) (n : ℕ) where
  impulse : ℕ → ℝ
  cap : ℕ → ℕ → ℝ
  value : ℝ → ℕ → ℝ
  impulse_limit : Tendsto impulse atTop (𝓝 (E.impulse T n P))
  cap_limit : ∀ j, Tendsto (cap j) atTop (𝓝 (E.cap T n j P))
  central : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ ε > 0, ∃ j,
    ∀ᶠ i in atTop, value a i ≤ cap j i + ε
  ends : ∀ j, ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ),
    ∀ᶠ i in atTop, cap j i ≤ value a i + C * a

variable {X : Type*} [TopologicalSpace X] {K : Set X} {P : X}
  {E : Experiment K} {T : ℝ} {n : ℕ} {b : ℕ → ℝ}

namespace Pressure

variable (H : Pressure E P T n)

/-- Half of impulse minus truncated pressure with inner angle r b. -/
def read (b : ℕ → ℝ) (z : ℝ × ℕ × ℕ) :=
  (H.impulse z.2.2 - H.value (z.1 * b z.2.1) z.2.2) / 2

private theorem scale (hb : Tendsto b atTop (𝓝[>] 0)) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun k => r * b k) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [mul_zero] using (hb.mono_right nhdsWithin_le_nhds).const_mul r
  · exact (hb.eventually self_mem_nhdsWithin).mono fun _ hk => mul_pos hr hk

private theorem fixed (j : ℕ) :
    Tendsto (fun i => (H.impulse i - H.cap j i) / 2) atTop (𝓝 (E.reading T n j P)) :=
  (H.impulse_limit.sub (H.cap_limit j)).div_const _

theorem upper (hb : Tendsto b atTop (𝓝[>] 0)) (j : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ z in contacts, H.read b z ≤ E.reading T n j P + ε := by
  obtain ⟨C, hc⟩ := H.ends j
  rw [eventually_curry_iff]
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hs := scale hb (show 0 < r from hr)
  have hv := (hs.mono_right nhdsWithin_le_nhds).const_mul C
  rw [mul_zero] at hv
  rw [eventually_curry_iff]
  filter_upwards [hs.eventually hc, hv.eventually_lt_const he] with k hk hsmall
  filter_upwards [hk, (H.fixed j).eventually_lt_const
    (lt_add_of_pos_right _ (half_pos he))] with i hi hi'
  unfold read
  linarith only [hi, hi', hsmall]

/-- A finite reading on one subcolumn bounds every cap from above.
The cap index in the central comparison may depend on the fixed
angle. Choosing one nearly extremal cap makes it independent of it. -/
theorem lower (hb : Tendsto b atTop (𝓝[>] 0))
    (hf : ∃ L : ℝ, ∃ᶠ z in contacts, L ≤ H.read b z) (ε : ℝ) (he : 0 < ε) :
    ∃ j : ℕ, ∃ᶠ z in contacts, E.reading T n j P ≤ H.read b z + ε := by
  obtain ⟨L, hL⟩ := hf
  have : contacts.NeBot := (frequently_true_iff_neBot contacts).mp
    (hL.mono fun _ _ => trivial)
  let v j := E.reading T n j P
  have hv : BddBelow (range v) := by
    refine ⟨L - 1, ?_⟩
    rintro _ ⟨j, rfl⟩
    obtain ⟨_, h₁, h₂⟩ := (hL.and_eventually (H.upper hb j 1 zero_lt_one)).exists
    exact sub_le_iff_le_add.mpr (h₁.trans h₂)
  obtain ⟨j, hj⟩ := exists_lt_of_ciInf_lt
    (lt_add_of_pos_right (⨅ k, v k) (half_pos he))
  refine ⟨j, Eventually.frequently ?_⟩
  rw [eventually_curry_iff]
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [eventually_curry_iff]
  filter_upwards [(scale hb (show 0 < r from hr)).eventually H.central] with k hk
  obtain ⟨l, hl⟩ := hk _ (half_pos he)
  have hle := ciInf_le hv l
  have he' : 0 < ε / 4 := by linarith only [he]
  filter_upwards [hl, (H.fixed l).eventually_const_lt (sub_lt_self _ he')] with i hi hi'
  change v j ≤ (H.impulse i - H.value (r * b k) i) / 2 + ε
  change v l - ε / 4 < _ at hi'
  linarith only [hj, hle, hi, hi']

end Pressure

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
