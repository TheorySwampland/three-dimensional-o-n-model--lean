module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Limit
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith

/-! A common strict descent on the cluster set gives a bounded increase
on all sufficiently late real intervals of the original trajectory. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law

open Filter Set
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {Y : ℝ → X} {K : Set X}
  {G : ℝ → ℝ} {g : ℝ → X → ℝ} {T : ℝ}

/-- The translation parameter is allowed to vary along a realization. -/
def Moving (Y : ℝ → X) (G : ℝ → ℝ) (g : ℝ → X → ℝ) : Prop :=
  ∀ {t u : ℕ → ℝ} {P : X} {s : ℝ}, Tendsto t atTop atTop →
    Tendsto (Y ∘ t) atTop (𝓝 P) → Tendsto u atTop (𝓝 s) →
    Tendsto (fun n => G (t n + u n) - G (t n)) atTop (𝓝 (g s P))

private theorem descent (h : Trajectory Y K) (hm : Moving Y G g) (hg : ∀ P ∈ K, g T P < 0) :
    ∀ᶠ t in atTop, G (t + T) ≤ G t := by
  by_contra hn
  have hb : ∃ᶠ t in atTop, ¬ G (t + T) ≤ G t := not_eventually.mp hn
  choose t ht hu using fun n : ℕ => frequently_atTop.mp hb (n : ℝ)
  have ht' := tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
  obtain ⟨P, hP, k, hk, hY⟩ := h.extract ht'
  have hv := hm (ht'.comp hk.tendsto_atTop) hY (tendsto_const_nhds (x := T))
  obtain ⟨i, hi⟩ := (hv.eventually_lt_const (hg P hP)).exists
  exact hu (k i) (sub_neg.mp hi).le

private theorem remainder_bound (h : Trajectory Y K) (hm : Moving Y G g) (T : ℝ) :
    ∃ B : ℝ, ∀ᶠ t in atTop, ∀ u ∈ Icc 0 T, G (t + u) - G t ≤ B := by
  by_contra! hn
  choose t ht u hu hb using fun n : ℕ => frequently_atTop.mp (hn (n : ℝ)) (n : ℝ)
  have ht' := tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
  obtain ⟨P, _, k, hk, hY⟩ := h.extract ht'
  obtain ⟨s, _, l, hl, hs⟩ := isCompact_Icc.tendsto_subseq (x := u ∘ k) (fun n => hu (k n))
  have hkl := (hk.comp hl).tendsto_atTop
  have hv := hm (ht'.comp hkl) (hY.comp hl.tendsto_atTop) hs
  obtain ⟨i, hi, hi'⟩ := ((hv.eventually_lt_const (lt_add_one (g s P))).and
    ((tendsto_natCast_atTop_atTop.comp hkl).eventually (eventually_gt_atTop (g s P + 1)))).exists
  exact (hb (k (l i))).not_ge (hi.trans hi').le

theorem bounded_increase (h : Trajectory Y K) (hm : Moving Y G g)
    (hT : 0 < T) (hg : ∀ P ∈ K, g T P < 0) :
    ∃ B : ℝ, ∀ᶠ t in atTop, ∀ s ≥ t, G s - G t ≤ B := by
  obtain ⟨B, hb⟩ := remainder_bound h hm T
  obtain ⟨R, hR⟩ := eventually_atTop.mp ((descent h hm hg).and hb)
  refine ⟨B, eventually_atTop.mpr ⟨R, fun t ht s hs => ?_⟩⟩
  have hstep (n : ℕ) : G (t + n * T) ≤ G t := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact (hR _ (ht.trans (le_add_of_nonneg_right (by positivity)))).1.trans ih
  let n : ℕ := ⌊(s - t) / T⌋₊
  have h₁ : n * T ≤ s - t := (le_div_iff₀ hT).mp
    (Nat.floor_le (div_nonneg (sub_nonneg.mpr hs) hT.le))
  have h₂ : s - t < (n + 1 : ℝ) * T := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one _)
  have hu : s - (t + n * T) ∈ Icc 0 T := ⟨by linarith, by linarith⟩
  have he := (hR (t + n * T) (ht.trans (le_add_of_nonneg_right (by positivity)))).2 _ hu
  rw [add_sub_cancel] at he
  exact (sub_le_sub_left (hstep n) _).trans he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law
