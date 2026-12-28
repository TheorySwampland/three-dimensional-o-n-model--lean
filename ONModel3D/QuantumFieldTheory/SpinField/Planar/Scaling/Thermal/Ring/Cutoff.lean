module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Dose
import Mathlib.Tactic.Linarith

/-! Both wall readings have a positive lower bound on a successful cut
at any sufficiently large dose. Each row may use its own trial, its
own cut graph and its own choice of the end to observe. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion

open Filter MeasureTheory NonGaussian
open NonGaussian.Threshold (betaChi_pos)
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {B K : ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {d : ℝ} {v : Belt Ω B K}
    {z : Cost} {a : Trial Ω} {n : ℕ} {b δ : ℝ} {P : ProbabilityMeasure Ω}

/-- A test threshold depending only on the two geometrical parameters,
the two-wall normalization and the comparison constants. -/
def Cost.threshold (z : Cost) (B K : ℕ) (d : ℝ) : ℝ :=
  (z.lower B d * Ring.inner B K ^ d / 2) / (z.factor * (4 * z.single + 5))

theorem Cost.threshold_pos (z : Cost) (hB : 8 < B) (hK : 256 ≤ K) (d : ℝ) :
    0 < z.threshold B K d :=
  div_pos (half_pos (mul_pos (z.lower_pos hB d)
    (Real.rpow_pos_of_pos (Ring.inner_pos hB hK) d)))
    (mul_pos z.factor_pos (by have := z.single_pos; positivity))

theorem Cut.above (h : Cut v a z n b δ P)
    (hg : weight B K d / 2 ≤ (a.critical v n).real a.good)
    (hδ : δ ≤ z.threshold B K d)
    (hpair : v.window.pair n b < z.lower B d * Ring.inner B K ^ d / 2) (e : Bool) :
    z.threshold B K d < a.read v.spin (v.law n b) e := by
  have hf := z.factor_pos
  have hs := z.single_pos
  have he : z.factor * (4 * z.single + 5) * z.threshold B K d =
      z.lower B d * Ring.inner B K ^ d / 2 := by
    rw [Cost.threshold, mul_div_cancel₀ _ (by positivity)]
  have ha := h.compare hg
  have hm : min (z.factor * (4 * z.single) * a.read v.spin (v.law n b) false)
      (z.factor * (4 * z.single) * a.read v.spin (v.law n b) true) ≤
      z.factor * (4 * z.single) * a.read v.spin (v.law n b) e := by
    cases e
    · exact min_le_left _ _
    · exact min_le_right _ _
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ z.factor * (4 * z.single) by positivity)
  linarith only [ha, hm, he, hpair,
    mul_le_mul_of_nonneg_left hδ (show 0 ≤ z.factor * 5 by positivity)]

/-- The collar is fixed before the dose and the trial. In particular,
the auxiliary bond experiment can be chosen after the two cutoffs. -/
theorem Belt.above (v : Belt Ω B K) (z : Cost) (d : ℝ)
    (hν : IsFreeBoundaryState betaChi ν) (hp : Positive betaChi (Unit.T ν) m) :
    ∃ Q > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ q ≥ Q,
      let b := temperature betaChi (Unit.T ν) n q
      b ∈ Set.Icc (betaChi / 2) betaChi → ∀ (a : Trial Ω) (δ : ℝ) (P : ProbabilityMeasure Ω),
        weight B K d / 2 ≤ (a.critical v n).real a.good →
        δ ≤ z.threshold B K d → Cut v a z n b δ P →
        ∀ e, z.threshold B K d < a.read v.spin (v.law n b) e := by
  obtain ⟨Q, hQ, h⟩ := v.window.small hν hp (half_pos (mul_pos (z.lower_pos v.collar d)
    (Real.rpow_pos_of_pos (Ring.inner_pos v.collar v.size) d)))
  refine ⟨Q, hQ, h.mono ?_⟩
  intro n hn q hq b hb a δ P hg hδ hcut
  exact hcut.above hg hδ ((le_abs_self _).trans_lt (hn q hq hb))

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {f : ι → Trial Ω}

/-- For each large fixed dose only an eventual upper bound on the
comparison error is needed. No thermal pairing limit is required. -/
def Comparisons (l : Filter ι) (v : Belt Ω B K) (N : ι → ℕ) (f : ι → Trial Ω)
    (z : Cost) (T : ℕ → ℝ) (d : ℝ) : Prop :=
  ∀ᶠ q : ℝ in atTop, ∀ᶠ i in l,
    let b := temperature betaChi T (N i) q
    Ring.Fits B K (N i) → b ∈ Set.Icc (betaChi / 2) betaChi →
      ∃ δ ≤ z.threshold B K d, ∃ P, Cut v (f i) z (N i) b δ P

theorem Comparisons.both (h : Comparisons l v N f z (Unit.T ν) d)
    (hν : IsFreeBoundaryState betaChi ν) (hT : Tendsto (Unit.T ν) atTop atTop)
    (hp : Positive betaChi (Unit.T ν) m) (hn : Tendsto N l atTop)
    (hc : Charged l v N d f) :
    ∀ᶠ q : ℝ in atTop, ∀ᶠ i in l, ∀ e,
      z.threshold B K d < reading v f (Unit.T ν) N q e i := by
  obtain ⟨Q, hQ, hw⟩ := v.above z d hν hp
  filter_upwards [h, eventually_ge_atTop Q] with q hq hq'
  have ht := Ring.eventually_band (u := id) betaChi_pos hT q
  filter_upwards [hq, hc.eventually_good, hn.eventually (Ring.eventually_fits v.collar v.size),
    hn.eventually ht, hn.eventually hw] with i hi he hf ht' hw'
  obtain ⟨hl, _, hu⟩ := ht' _ ⟨hQ.le.trans hq', le_rfl⟩
  obtain ⟨δ, hδ, P, hc'⟩ := hi hf ⟨hl, hu⟩
  exact hw' q hq' ⟨hl, hu⟩ (f i) δ P he hδ hc'

/-- It suffices to obtain the disappearing wall on a finer nonempty
filter, for an unbounded set of real doses. -/
theorem Comparisons.excludes (h : Comparisons l v N f z (Unit.T ν) d)
    (hν : IsFreeBoundaryState betaChi ν) (hT : Tendsto (Unit.T ν) atTop atTop)
    (hp : Positive betaChi (Unit.T ν) m) (hn : Tendsto N l atTop)
    (hc : Charged l v N d f)
    (hz : ∃ᶠ q : ℝ in atTop, ∃ (t : Filter ι) (_ : t.NeBot) (_ : t ≤ l) (e : Bool),
      Tendsto (reading v f (Unit.T ν) N q e) t (𝓝 0)) : False := by
  obtain ⟨q, ⟨t, ht, hle, e, hzero⟩, hx⟩ := (hz.and_eventually (h.both hν hT hp hn hc)).exists
  obtain ⟨i, hi, hi'⟩ := ((hx.filter_mono hle).and
    (hzero.eventually_lt_const (z.threshold_pos v.collar v.size d))).exists
  exact (hi e).not_ge hi'.le

theorem comparisons_of_errors {T : ℕ → ℝ}
    (h : ∀ᶠ q : ℝ in atTop, ∃ δ : ι → ℝ, Tendsto δ l (𝓝 0) ∧ ∀ᶠ i in l,
      let b := temperature betaChi T (N i) q
      Ring.Fits B K (N i) → b ∈ Set.Icc (betaChi / 2) betaChi →
        ∃ P, Cut v (f i) z (N i) b (δ i) P) :
    Comparisons l v N f z T d := by
  filter_upwards [h] with q hq
  obtain ⟨δ, hδ, hc⟩ := hq
  filter_upwards [hδ.eventually_le_const (z.threshold_pos v.collar v.size d), hc]
    with i hi hc' b hf hb
  exact ⟨δ i, hi, hc' hf hb⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion
