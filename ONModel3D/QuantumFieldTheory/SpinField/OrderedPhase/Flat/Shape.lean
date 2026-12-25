module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.AxialProfile
public import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Topology.Sequences
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-! Sequential compactness of the axial profiles for the flat limits of
large-charge/exponent.md. An antitone profile whose quadratic weight is
monotone is continuous with a universal modulus. Convergence at the rational
points therefore gives convergence at every positive point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat

open Filter Set QFTInfra.Foundation
open Critical (AxialProfile)
open scoped Topology

variable {B : ℝ → ℝ} {r t c C : ℝ}

/-- The order properties of a profile on the whole positive axis. -/
structure Shape (B : ℝ → ℝ) : Prop where
  nonneg : ∀ t : ℝ, 0 < t → 0 ≤ B t
  decreasing : AntitoneOn B (Ioi 0)
  weighted : MonotoneOn (fun t => t ^ 2 * B t) (Ioi 0)

theorem Shape.le_ratio (h : Shape B) (hr : 0 < r) (hrt : r ≤ t) : B r ≤ (t / r) ^ 2 * B t := by
  have hw : r ^ 2 * B r ≤ t ^ 2 * B t := h.weighted hr (hr.trans_le hrt) hrt
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
  exact hw

theorem Shape.le_one (h : Shape B) (ht : 0 < t) : B t ≤ B 1 * (1 + t⁻¹) ^ 2 := by
  have h1 := h.nonneg 1 one_pos
  have hi := inv_pos.mpr ht
  rcases le_total t 1 with hle | hle
  · refine (h.le_ratio ht hle).trans ?_
    rw [one_div, mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hi.le (by linarith) 2) h1
  · exact (h.decreasing one_pos ht hle).trans
      (le_mul_of_one_le_right h1 (one_le_pow₀ (by linarith)))

theorem Shape.continuousAt (h : Shape B) (ht : 0 < t) : ContinuousAt B t := by
  have hc : ContinuousAt (fun r : ℝ => (t / r) ^ 2 * B t) t := by
    have := ht.ne'
    fun_prop (disch := assumption)
  have h1 : (t / t) ^ 2 * B t = B t := by rw [div_self ht.ne', one_pow, one_mul]
  have hl := hc.tendsto.min (tendsto_const_nhds (x := B t))
  have hu := hc.tendsto.max (tendsto_const_nhds (x := B t))
  rw [h1, min_self] at hl
  rw [h1, max_self] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [lt_mem_nhds ht] with r hr
    rcases le_total r t with hle | hle
    · exact (min_le_right _ _).trans (h.decreasing hr ht hle)
    · refine (min_le_left _ _).trans
        ((mul_le_mul_of_nonneg_left (h.le_ratio ht hle) (sq_nonneg _)).trans_eq ?_)
      have := ht.ne'
      have := hr.ne'
      field_simp
  · filter_upwards [lt_mem_nhds ht] with r hr
    rcases le_total r t with hle | hle
    · exact (h.le_ratio hr hle).trans (le_max_left _ _)
    · exact (h.decreasing ht hr hle).trans (le_max_right _ _)

theorem Shape.rescale (h : Shape B) (hc : 0 ≤ c) (hr : 0 < r) :
    Shape (fun t => c * B (r * t)) := by
  refine ⟨fun t ht => mul_nonneg hc (h.nonneg _ (mul_pos hr ht)), ?_, ?_⟩
  · intro x hx y hy hxy
    exact mul_le_mul_of_nonneg_left (h.decreasing (mul_pos hr hx) (mul_pos hr hy)
      (mul_le_mul_of_nonneg_left hxy hr.le)) hc
  · intro x hx y hy hxy
    have hw : (r * x) ^ 2 * B (r * x) ≤ (r * y) ^ 2 * B (r * y) :=
      h.weighted (mul_pos hr hx) (mul_pos hr hy) (mul_le_mul_of_nonneg_left hxy hr.le)
    have hs := mul_le_mul_of_nonneg_left hw (show 0 ≤ c * (r ^ 2)⁻¹ by positivity)
    have he (z : ℝ) : c * (r ^ 2)⁻¹ * ((r * z) ^ 2 * B (r * z)) = z ^ 2 * (c * B (r * z)) := by
      field_simp
    rwa [he, he] at hs

/-- The profile is continued by its value at the end of the unit window. -/
theorem shape_clip {w : Point 2 → ℝ} {A : ℝ → ℝ} (h : AxialProfile w A) :
    Shape (fun t => A (min 1 t)) := by
  have hm {t : ℝ} (ht : 0 < t) : min 1 t ∈ Ioc (0 : ℝ) 1 := ⟨lt_min one_pos ht, min_le_left _ _⟩
  refine ⟨fun t ht => h.nonneg _ (hm ht), fun x hx y hy hxy =>
    h.decreasing (hm hx) (hm hy) (min_le_min_left 1 hxy), fun x hx y hy hxy => ?_⟩
  have hw : min 1 x ^ 2 * A (min 1 x) ≤ min 1 y ^ 2 * A (min 1 y) :=
    h.weighted (hm hx) (hm hy) (min_le_min_left 1 hxy)
  dsimp only
  rcases le_total y 1 with hy1 | hy1
  · rw [min_eq_right hy1, min_eq_right (hxy.trans hy1)] at hw ⊢
    exact hw
  · have hn := h.nonneg 1 ⟨one_pos, le_rfl⟩
    rw [min_eq_left hy1] at hw ⊢
    rcases le_total x 1 with hx1 | hx1
    · rw [min_eq_right hx1] at hw ⊢
      exact hw.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one hy1 2) hn)
    · rw [min_eq_left hx1]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_of_lt hx) hxy 2) hn

variable {F : ℕ → ℝ → ℝ} {b : ℝ → ℝ}

theorem shape_of_tendsto {l : Filter ℕ} [l.NeBot] (h : ∀ k, Shape (F k))
    (ht : ∀ t : ℝ, 0 < t → Tendsto (fun k => F k t) l (𝓝 (b t))) : Shape b :=
  ⟨fun t h0 => ge_of_tendsto' (ht t h0) fun k => (h k).nonneg t h0,
    fun x hx y hy hxy => le_of_tendsto_of_tendsto' (ht y hy) (ht x hx)
      fun k => (h k).decreasing hx hy hxy,
    fun x hx y hy hxy => le_of_tendsto_of_tendsto' ((ht x hx).const_mul (x ^ 2))
      ((ht y hy).const_mul (y ^ 2)) fun k => (h k).weighted hx hy hxy⟩

theorem tendsto_of_rational (h : ∀ k, Shape (F k)) (hb : Shape b)
    (hq : ∀ r : ℚ, 0 < (r : ℝ) → Tendsto (fun k => F k r) atTop (𝓝 (b r))) (ht : 0 < t) :
    Tendsto (fun k => F k t) atTop (𝓝 (b t)) := by
  have hc : ContinuousAt (fun r : ℝ => (t / r) ^ 2 * b t) t := by
    have := ht.ne'
    fun_prop (disch := assumption)
  have h1 : (t / t) ^ 2 * b t = b t := by rw [div_self ht.ne', one_pow, one_mul]
  refine tendsto_order.mpr ⟨fun c hct => ?_, fun c hct => ?_⟩
  · have hn : ∀ᶠ r in 𝓝 t, c < (t / r) ^ 2 * b t := hc.eventually_const_lt (hct.trans_eq h1.symm)
    obtain ⟨u, hu, hs⟩ := exists_Ico_subset_of_mem_nhds hn (exists_gt t)
    obtain ⟨r, htr, hru⟩ := exists_rat_btwn hu
    have hr : (0 : ℝ) < r := ht.trans htr
    have hm := hb.le_ratio ht htr.le
    have hl : c < b r := by
      refine lt_of_lt_of_le (hs ⟨htr.le, hru⟩) ?_
      have hp := mul_le_mul_of_nonneg_left hm (sq_nonneg (t / r))
      refine hp.trans_eq ?_
      field_simp
    filter_upwards [(hq r hr).eventually_const_lt hl] with k hk
    exact hk.trans_le ((h k).decreasing ht hr htr.le)
  · have hn : ∀ᶠ r in 𝓝 t, (t / r) ^ 2 * b t < c := hc.eventually_lt_const (h1.trans_lt hct)
    obtain ⟨u, hu, hs⟩ := exists_Ioc_subset_of_mem_nhds hn (exists_lt t)
    obtain ⟨r, hur, hrt⟩ := exists_rat_btwn (max_lt hu ht)
    have hr : (0 : ℝ) < r := (le_max_right _ _).trans_lt hur
    have hl : b r < c := (hb.le_ratio hr hrt.le).trans_lt
      (hs ⟨(le_max_left _ _).trans_lt hur, hrt.le⟩)
    filter_upwards [(hq r hr).eventually_lt_const hl] with k hk
    exact ((h k).decreasing hr ht hrt.le).trans_lt hk

theorem exists_subseq_shape (h : ∀ k, Shape (F k)) (hC : ∀ k, F k 1 ≤ C) :
    ∃ (φ : ℕ → ℕ) (b : ℝ → ℝ), StrictMono φ ∧ Shape b ∧
      ∀ t : ℝ, 0 < t → Tendsto (fun j => F (φ j) t) atTop (𝓝 (b t)) := by
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hx (t : ℝ) : ∃ y : ℝ, 0 < t → Tendsto (fun k => F k t) U (𝓝 y) := by
    by_cases ht : 0 < t
    · have hm : ∀ k, F k t ∈ Icc 0 (C * (1 + t⁻¹) ^ 2) := fun k =>
        ⟨(h k).nonneg t ht, ((h k).le_one ht).trans
          (mul_le_mul_of_nonneg_right (hC k) (sq_nonneg _))⟩
      obtain ⟨y, _, hy⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map fun k => F k t)
        (le_principal_iff.mpr (Ultrafilter.mem_map.mpr (univ_mem' hm)))
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h0 => (ht h0).elim⟩
  choose b hb using hx
  have hs : Shape b := shape_of_tendsto h hb
  let x (k : ℕ) (r : {r : ℚ // 0 < (r : ℝ)}) : ℝ := F k r.val
  have hp : Tendsto x U (𝓝 fun r => b r.val) := tendsto_pi_nhds.mpr fun r => hb _ r.property
  obtain ⟨φ, hφ, hl⟩ := (hp.mapClusterPt.mono hU).tendsto_subseq
  exact ⟨φ, b, hφ, hs, fun t ht => tendsto_of_rational (fun k => h (φ k)) hs
    (fun r hr => tendsto_pi_nhds.mp hl ⟨r, hr⟩) ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat
end
