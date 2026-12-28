module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion

/-! Excluding a charge requires less than the full liminf in Te7.
One realization of the charge supplies a lower bound at arbitrarily late
indices. Diagonal selection and monotonicity give a common capped
subsequence without assuming an ordinary limit of any heated pairing. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal

open Filter MeasureTheory NonGaussian
open NonGaussian.Threshold (betaChi_pos)
open scoped Topology

variable {T : ℕ → ℝ} {u : ℕ → ℕ} {B K : ℕ}

namespace Ring.Window

/-- At stage `k` use the fixed dose `k + 1` to cover a whole interval.
The comparison holds along the original sequence for this fixed integer
dose, so the selected indices can be taken arbitrarily late. -/
theorem capped_subsequence {M A L : ℝ} (w : Window betaChi m B K M A)
    (hu : Tendsto u atTop atTop) (hT : Tendsto (fun i => T (u i)) atTop atTop)
    (hL : 0 < L)
    (h : ∀ k : ℕ, ∃ᶠ i in atTop, L ≤ w.pairing T u (k + 1 : ℝ) i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Capped betaChi T m (u ∘ φ) := by
  have hh := width_pos w.collar w.size
  have hk : (256 : ℝ) ≤ K := by exact_mod_cast w.size
  have hD : 0 < 4 * ((K : ℝ) - 21) := by linarith
  have hC : 0 < M * (A * patches K) ^ 4 := by
    have hM := w.moment_pos
    have hA := w.transfer_pos
    unfold patches
    positivity
  have hfrequent (k : ℕ) : ∃ᶠ i in atTop,
      ∀ q ∈ Set.Icc 0 (k + 1 : ℝ), L ≤ w.pairing T u q i := by
    refine ((h k).and_eventually (w.eventually_compare betaChi_pos hu hT (k + 1))).mono ?_
    exact fun _ hi q hq => hi.1.trans (hi.2 q hq).1
  obtain ⟨φ, hφ, hf⟩ := extraction_forall_of_frequently hfrequent
  refine ⟨φ, hφ, capped_of_ring (E := fun q i => w.pairing T u q (φ i))
    (hu.comp hφ.tendsto_atTop) hL hC hD hh ?_ ?_⟩
  · intro q hq
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop q)] with i hi
    exact hf i q ⟨hq.le, hi.trans (le_add_of_nonneg_right zero_le_one)⟩
  · intro q hq
    exact (hφ.tendsto_atTop.eventually (w.eventually_compare betaChi_pos hu hT q)).mono
      fun _ hi => (hi q ⟨hq.le, le_rfl⟩).2.2

end Ring.Window

namespace Exclusion

open Thermal.Ring (inner)

variable {Ω ι : Type*} [MeasurableSpace Ω] {l : Filter ι} [l.NeBot] {j : ι → ℕ}
  {v : Belt Ω B K} {a : ι → Trial Ω} {z : Cost} {d q y : ℝ}

/-- A single cut estimate and one vanishing wall on the charge filter
give a cofinal set of ordinary indices at that dose. -/
theorem frequent_pairing (hj : Tendsto j l atTop) (hc : Charged l v (u ∘ j) d a)
    {δ : ι → ℝ} (hδ : Tendsto δ l (𝓝 0))
    (hcut : ∀ᶠ i in l, ∃ P, Cut v (a i) z (u (j i)) (temperature betaChi T (u (j i)) q) (δ i) P)
    (hw : ∃ e, Tendsto (reading v a T (u ∘ j) q e) l (𝓝 0)) :
    ∃ᶠ i in atTop, z.lower B d * inner B K ^ d / 2 ≤ v.window.pairing T u q i := by
  obtain ⟨e, he⟩ := hw
  have hL := mul_pos (z.lower_pos v.collar d) (Real.rpow_pos_of_pos (Ring.inner_pos v.collar v.size) d)
  let F (k : Bool) (i : ι) := z.factor * (4 * z.single) * reading v a T (u ∘ j) q k i
  have hpay : Tendsto (fun i => F e i + z.factor * (5 * δ i)) l (𝓝 0) := by
    simpa only [F, mul_zero, add_zero] using
      (he.const_mul (z.factor * (4 * z.single))).add ((hδ.const_mul 5).const_mul z.factor)
  refine hj.frequently (Eventually.frequently ?_)
  filter_upwards [hc.eventually_good, hcut, hpay.eventually_lt_const (half_pos hL)]
    with i hg hi hs
  obtain ⟨P, hP⟩ := hi
  have hmin : min (F false i) (F true i) ≤ F e i := by
    cases e
    · exact min_le_left _ _
    · exact min_le_right _ _
  have h : z.lower B d * inner B K ^ d ≤
      min (F false i) (F true i) + v.window.pairing T u q (j i) + z.factor * (5 * δ i) :=
    hP.compare hg
  linarith only [hmin, h, hs]

/-- The comparison and one-wall parts of Fl12 and Do3 alone suffice
for exclusion. Only positive integer doses are tested. There is no
hypothesis on convergence of the magnetic pairing away from `l`. -/
theorem impossible_of_filter (hT : Tendsto T atTop atTop) (hu : Tendsto u atTop atTop)
    (hr : Ratio T u y) (hp : Positive betaChi T m) (hj : Tendsto j l atTop)
    (hc : Charged l v (u ∘ j) d a)
    (hd : ∀ k : ℕ, ∃ δ : ι → ℝ, Tendsto δ l (𝓝 0) ∧ ∀ᶠ i in l,
      let n := u (j i)
      let b := temperature betaChi T n (k + 1 : ℝ)
      Ring.Fits B K n → b ∈ Set.Icc (betaChi / 2) betaChi → ∃ P, Cut v (a i) z n b (δ i) P)
    (hw : ∀ k : ℕ, ∃ e, Tendsto (reading v a T (u ∘ j) (k + 1 : ℝ) e) l (𝓝 0)) :
    False := by
  have hL := mul_pos (z.lower_pos v.collar d) (Real.rpow_pos_of_pos (Ring.inner_pos v.collar v.size) d)
  have hfr (k : ℕ) : ∃ᶠ i in atTop,
      z.lower B d * inner B K ^ d / 2 ≤ v.window.pairing T u (k + 1 : ℝ) i := by
    obtain ⟨δ, hδ, hcut⟩ := hd k
    refine frequent_pairing hj hc hδ ?_ (hw k)
    have hfit := (hu.comp hj).eventually (Ring.eventually_fits v.collar v.size)
    have htemp := hj.eventually (Ring.eventually_band betaChi_pos (hT.comp hu) (k + 1))
    filter_upwards [hfit, htemp, hcut] with i hi ht hi'
    obtain ⟨hlo, _, hhi⟩ := ht _ ⟨by positivity, le_rfl⟩
    exact hi' hi ⟨hlo, hhi⟩
  obtain ⟨φ, hφ, hcap⟩ := v.window.capped_subsequence hu (hT.comp hu) (half_pos hL) hfr
  have hratio : Ratio T (u ∘ φ) y := fun k hk => (hr k hk).comp hφ.tendsto_atTop
  exact not_capped betaChi_pos hT m_antitoneOn (hu.comp hφ.tendsto_atTop) hratio hp hcap

end Exclusion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal
