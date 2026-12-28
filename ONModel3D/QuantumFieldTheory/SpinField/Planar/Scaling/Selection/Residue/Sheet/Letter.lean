module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Sheet.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Visit
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! On a fast step the speed is little-o of the displacement from
every eligible stationary reference. A full stationary sheet supplies
a reference with exactly matching detector reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Sheet

open Filter Reference
open scoped Topology

variable {ι E : Type*} [NormedAddCommGroup E]
  {l : Filter ι} {γ : ℝ} {w ε e : ι → ℝ} {d v : ι → ℤ → ℝ} {y : ι → ℤ → E}

/-- The threshold separating fast and slow steps remains explicit,
so no subsequence has to be chosen. -/
theorem Response.separation (h : Response l γ (fun i => w i ^ 2) e d v y)
    (hw : Tendsto w l (𝓝 0)) (hn : ∀ᶠ i in l, 0 ≤ w i)
    (hd : ∃ c > (0:ℝ), ∀ᶠ i in l, 2 * ε i ≤ w i → c * w i ≤ ‖y i 1 - y i 0‖) :
    ∀ δ > (0:ℝ), ∀ᶠ i in l, 2 * ε i ≤ w i → w i ≤ δ * ‖y i 0‖ := by
  obtain ⟨c, hc, hh⟩ := hd
  intro δ hδ
  obtain ⟨K, hK, hk⟩ := h.displacement (c / 2 * δ) (by positivity)
  have hs := hw.const_mul K
  rw [mul_zero] at hs
  filter_upwards [hn, hh, hk, hs.eventually_le_const (half_pos hc)] with i hi ht hu hs' he
  have he' : K * w i ^ 2 ≤ c / 2 * w i := by
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hs' hi
  apply le_of_mul_le_mul_left _ (half_pos hc)
  linarith only [ht he, hu, he']

variable {A H : Type*} [Fintype A] [MeasurableSpace A] [TopologicalSpace A]
  [DiscreteTopology A] [BorelSpace A] [NormedSpace ℝ E] [NormedAddCommGroup H]
  {b : ℕ} {K : Channel b A} {X : Detector A E} {p : E → Table A}
  {U : E → Reader A} {G : E → Source} {h : E → H} {q : ι → ℤ → Letters A}

/-- Estimates at actual visits. The comparison is only requested for
stationary laws with the specified table, without identifying any of
these laws with an actual limit. -/
structure Trial (l : Filter ι) (w ε : ι → ℝ) (K : Channel b A) (X : Detector A E)
    (p : E → Table A) (q : ι → ℤ → Letters A) : Prop where
  near : Tendsto (fun i => X.read (q i 0)) l (𝓝 (X.eval (p 0)))
  detected : ∃ c > (0:ℝ), ∀ᶠ i in l, 2 * ε i ≤ w i →
    c * w i ≤ ‖X.read (q i 1) - X.read (q i 0)‖
  response : ∀ (z : ι → E) (r : ι → Letters A), Tendsto z l (𝓝 0) →
    (∀ᶠ i in l, Stationary K (p (z i)) (r i)) →
    ∃ γ e d, Response l γ (fun i => w i ^ 2) e d d (fun i j => X.read (r i) - X.read (q i j))

theorem Trial.slow (t : Trial l w ε K X p q) (R : Family K X h U G p)
    (hf : ∀ᶠ z in 𝓝 0, h z = 0) (hw : Tendsto w l (𝓝 0)) (hp : ∀ᶠ i in l, 0 < w i) :
    ∀ᶠ i in l, w i < 2 * ε i := by
  let z := fun i => X.read (q i 0) - X.read (R.letter 0)
  have hb : X.read (R.letter 0) = X.eval (p 0) :=
    congrArg X.eval R.base.letter.table
  have hz : Tendsto z l (𝓝 0) := by
    simpa only [z, hb, sub_self] using t.near.sub_const (X.eval (p 0))
  have hv := R.visit hz (hz.eventually hf)
  obtain ⟨γ, e, d, hc⟩ := t.response z (R.letter ∘ z) hz (hv.mono fun _ hi => hi.1.letter)
  let y := fun i j => X.read (R.letter (z i)) - X.read (q i j)
  have hm : ∃ c > (0:ℝ), ∀ᶠ i in l, 2 * ε i ≤ w i → c * w i ≤ ‖y i 1 - y i 0‖ := by
    obtain ⟨c, hh, hd⟩ := t.detected
    refine ⟨c, hh, hd.mono fun i hi ht => ?_⟩
    rw [show y i 1 - y i 0 = X.read (q i 0) - X.read (q i 1) by unfold y; abel,
      norm_sub_rev]
    exact hi ht
  have hs := hc.separation hw (hp.mono fun _ hi => hi.le) hm 1 zero_lt_one
  filter_upwards [hv, hp, hs] with i hi hi' ht
  have he : y i 0 = 0 := by
    unfold y
    rw [hi.2]
    unfold z
    abel
  exact lt_of_not_ge fun hge => hi'.not_ge (by
    simpa only [he, norm_zero, mul_zero] using (show w i ≤ 1 * ‖y i 0‖ from ht hge))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Sheet
end
