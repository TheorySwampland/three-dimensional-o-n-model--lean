module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Centre
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-! The lower edge of the tables can be observed before any use of
local spectral data. The window ends at a late low observation. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet

open Filter Set
open scoped Topology

variable {M : ℕ → ℝ → ℝ} {T L e w : ℕ → ℝ} {D : ℝ}

/-- Start the quiet argument without an a priori nonempty set of
stationary fields, or an angular level on arbitrary trajectories. -/
theorem exists_flat (hb : Bounded M) (ht : Window.Transport M T w D)
    (hs : Tables M T L e) :
    ∃ (k : ℕ → ℕ) (t : ℕ → ℝ) (q : ℝ), Tendsto k atTop atTop ∧
      Tendsto t atTop atTop ∧ (∀ i, T (k i) + 2 * L (k i) ≤ t i) ∧
      Window.Flat (M ∘ k) (L ∘ k) t q := by
  obtain ⟨q, lower, low⟩ := hb.edge ht
  obtain ⟨ε, _, hε, hz⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hsel (i : ℕ) : ∃ k ≥ i, ∃ t ≥ (i : ℝ), T k + 2 * L k ≤ t ∧
      ∀ u : ℝ, |u - t| ≤ L k → |M k u - q| < ε i := by
    have ha := hs.small.eventually_lt_const (show 0 < ε i / 4 by linarith [hε i])
    have hl := low (q + ε i / 2) (lt_add_of_pos_right _ (half_pos (hε i)))
    obtain ⟨k, hki, hL, hsl, he, hbound, hlow⟩ :=
      ((eventually_ge_atTop i).and ((hs.large.eventually_ge_atTop 0).and
        (hs.slope.and (ha.and ((lower _ (hε i)).and hl))))).exists
    obtain ⟨A, hA⟩ := eventually_atTop.mp hbound
    obtain ⟨s, hq, hi, hT, hAs⟩ :=
      (hlow.and_eventually ((eventually_ge_atTop ((i : ℝ) + L k)).and
        ((eventually_ge_atTop (T k + 3 * L k)).and
          (eventually_ge_atTop (A + 2 * L k))))).exists
    refine ⟨k, hki, s - L k, by linarith only [hi], by linarith only [hT], ?_⟩
    intro u hu
    obtain ⟨hu₁, hu₂⟩ := abs_le.mp hu
    have hus : u ≤ s := by linarith only [hu₂]
    have hst := hsl u s (by linarith only [hT, hu₁, hL]) hus
    have hx := hst.loss (left_mem_Icc.mpr hus) (right_mem_Icc.mpr hus) hus
    refine abs_lt.mpr ⟨by linarith only [hA u (by linarith only [hu₁, hAs])], ?_⟩
    rcases le_total (e k) 0 with hneg | hpos
    · have hn := mul_nonpos_of_nonpos_of_nonneg hneg (sub_nonneg.mpr hus)
      linarith only [hx, hn, hq, hε i]
    · have hp := mul_le_mul_of_nonneg_left
        (show s - u ≤ 2 * L k by linarith only [hu₁]) hpos
      linarith only [hx, hp, he, hq]
  choose k hk t htt hlate hflat using hsel
  refine ⟨k, t, q, tendsto_atTop_mono hk tendsto_id,
    tendsto_atTop_mono htt tendsto_natCast_atTop_atTop, hlate, ?_⟩
  intro r hr
  filter_upwards [hz.eventually_lt_const hr] with i hi u hu
  exact (hflat i u hu).trans hi

theorem centres_nonempty {X : Type*} [TopologicalSpace X] {Y : ℝ → X} {K : Set X}
    (hc : Trajectory Y K) (hb : Bounded M) (ht : Window.Transport M T w D)
    (hs : Tables M T L e) : (centres Y M T L).Nonempty := by
  obtain ⟨k, t, q, hk, htt, hlate, hflat⟩ := exists_flat hb ht hs
  obtain ⟨j, P, hj, hP⟩ := hc.compact t htt
  have hj' := hj.tendsto_atTop
  exact ⟨P, k ∘ j, t ∘ j, q, hk.comp hj', htt.comp hj',
    Eventually.of_forall fun i => hlate (j i), hflat.comp hj', hP⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet
