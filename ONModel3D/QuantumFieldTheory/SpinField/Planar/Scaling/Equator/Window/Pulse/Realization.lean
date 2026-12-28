module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Expense
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity

/-! Use only tables along realizations of a limiting field. The same
subsequence retains the locally uniform arm limit and identifies the
strip reading. Concavity is used on the original arms, with no regularity
of their limit at length zero. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse

open Filter Set UniqueCFT.Entropy.PulseWord
open scoped Topology

theorem OrderedArm.of_concave {e : ℝ → ℝ} (hz : e 0 = 0)
    (hm : MonotoneOn e (Ici 0)) (hc : ConcaveOn ℝ (Ici 0) e) :
    OrderedArm (fun v => e v / v) := by
  constructor
  · intro x hx
    exact div_nonneg (hz.symm.le.trans (hm self_mem_Ici hx.le hx.le)) hx.le
  · intro x hx y hy hxy
    have hs := hc.antitoneOn_slope_gt self_mem_Ici
      (show x ∈ {u ∈ Ici (0 : ℝ) | 0 < u} from ⟨le_of_lt hx, hx⟩)
      (show y ∈ {u ∈ Ici (0 : ℝ) | 0 < u} from ⟨le_of_lt hy, hy⟩) hxy
    simpa only [slope_def_field, hz, sub_zero] using hs
  · intro x hx y hy hxy
    change x * (e x / x) ≤ y * (e y / y)
    rw [mul_div_cancel₀ _ (ne_of_gt hx), mul_div_cancel₀ _ (ne_of_gt hy)]
    exact hm (le_of_lt hx) (le_of_lt hy) hxy

/-- Restore the undivided arm after any further extraction. -/
theorem arm_limit {e : ℕ → ℝ → ℝ} {q : ℝ → ℝ} {k : ℕ → ℕ}
    (hq : TendstoLocallyUniformlyOn (fun n v => e n v / v) q atTop (Ioi 0))
    (hk : Tendsto k atTop atTop) :
    TendstoLocallyUniformlyOn (e ∘ k) (fun v => v * q v) atTop (Ioi 0) := by
  refine Metric.tendstoLocallyUniformlyOn_iff.mpr fun ε hε x hx => ?_
  have hx' : 0 < x := hx
  obtain ⟨S, hS, hs⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp hq
    (ε / (x + 1)) (by positivity) x hx
  refine ⟨S ∩ Ioo 0 (x + 1), inter_mem hS (mem_nhdsWithin_of_mem_nhds
    (Ioo_mem_nhds hx' (lt_add_one x))), ?_⟩
  filter_upwards [hk.eventually hs] with n hn y hy
  have hl : 0 < y := hy.2.1
  have hdist := (lt_div_iff₀ (show 0 < x + 1 by positivity)).mp (hn y hy.1)
  have hl' := (mul_le_mul_of_nonneg_left hy.2.2.le dist_nonneg).trans_lt hdist
  refine lt_of_eq_of_lt ?_ hl'
  rw [Real.dist_eq, Real.dist_eq, mul_comm _ y, ← (show |y| = y from abs_of_pos hl),
    ← abs_mul, mul_sub, abs_of_pos hl, mul_div_cancel₀ _ hl.ne']
  rfl

variable {Ω : Type*} [TopologicalSpace Ω] {Y : ℝ → Ω} {K : Set Ω} {Z : Ω → ℝ}
  {X : ℝ → ℝ} {B C A H E : ℝ} {F : ℝ → ℝ → ℝ}

/-- Along a realization of a cluster law the physical strip rate
has its specified reading. -/
def StripReading (Y : ℝ → Ω) (K : Set Ω) (X : ℝ → ℝ) (Z : Ω → ℝ) : Prop :=
  ∀ P ∈ K, ∀ t : ℕ → ℝ, Tendsto t atTop atTop → Tendsto (Y ∘ t) atTop (𝓝 P) →
    Tendsto (X ∘ t) atTop (𝓝 (Z P))

theorem StripReading.bound (h : StripReading Y K X Z) (ha : Trajectory Y K)
    (hb : ∀ P ∈ K, Z P ≤ B) : ∀ᶠ s in atTop, X s ≤ B + 1 := by
  by_contra hn
  have he : ∃ᶠ s in atTop, ¬X s ≤ B + 1 := not_eventually.mp hn
  choose t ht hbad using fun n : ℕ => frequently_atTop.mp he (n : ℝ)
  have ht' := tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
  obtain ⟨P, hP, k, hk, hy⟩ := ha.extract ht'
  have hz := h P hP _ (ht'.comp hk.tendsto_atTop) hy
  obtain ⟨i, hi⟩ := (hz.eventually_le_const ((hb P hP).trans_lt (lt_add_one B))).exists
  exact hbad (k i) hi

/-- Build the lattice estimate from undivided positive arms, a strip
reading and the motion expense on each magnetic realization. -/
theorem lattice_of_realizations (ha : Trajectory Y K) (hs : StripReading Y K X Z)
    (hx : ∀ᶠ s in atTop, 0 ≤ X s) (hb : ∀ P ∈ K, Z P ≤ B)
    (hf : ∀ᶠ s in atTop, F 0 s = 0 ∧ MonotoneOn (fun v => F v s) (Ici 0) ∧
      ConcaveOn ℝ (Ici 0) (fun v => F v s))
    (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hm : ∀ P ∈ K, ∀ (t : ℕ → ℝ) (q : ℝ → ℝ), Tendsto t atTop atTop →
      Tendsto (Y ∘ t) atTop (𝓝 P) →
      TendstoLocallyUniformlyOn (fun n v => F v (t n)) (fun v => v * q v) atTop (Ioi 0) →
      ∀ h : ℝ, 0 < h → h < H → ∀ ε : ℝ, 0 < ε → ε < E →
      ∃ (d : Path → Path → ℝ) (I : Path → ℝ) (G : ℝ → ℝ),
        Motion d I q h ∧ Expense I G (Z P) h ε C A) :
    Lattice (fun v s => F v s / v) X (B + 1) (5 / 2 * (32 * C * A)) (min H 1)
      (min E (1 / 4)) := by
  refine lattice_of_tables (by positivity) (hx.and (hs.bound ha hb)) ?_ ?_
  · exact hf.mono fun _ h => OrderedArm.of_concave h.1 h.2.1 h.2.2
  intro t q z ht hz hq
  obtain ⟨P, hP, k, hk, hy⟩ := ha.extract ht
  have ht' := ht.comp hk.tendsto_atTop
  rw [tendsto_nhds_unique (hz.comp hk.tendsto_atTop) (hs P hP _ ht' hy)]
  exact tables_of_expense hC hA
    (hm P hP _ q ht' hy (arm_limit (e := fun n v => F v (t n)) hq hk.tendsto_atTop))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse
