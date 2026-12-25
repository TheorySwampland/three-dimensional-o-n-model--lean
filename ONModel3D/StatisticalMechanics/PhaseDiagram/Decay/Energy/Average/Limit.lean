module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Average.Layer
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.MeasureTheory.Function.Floor

/-! The limit of the scale averages of a lattice kernel along an ultrafilter,
summable/laplacian.md. It does not depend on the rounding of a ray, and the
convergence is uniform on compact rings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

/-- The lattice path below a ray. -/
def ray (x : Point 2) (t : ℝ) : Site := fun k => ⌊t * x k⌋

theorem near_ray (x : Point 2) : Near 1 x (ray x) where
  measurable := Measurable.of_eval fun k => (measurable_id.mul_const (x k)).floor
  close t _ k := by
    rw [abs_le]
    constructor <;> simp only [ray] <;> linarith [Int.floor_le (t * x k), Int.lt_floor_add_one (t * x k)]

theorem Near.mono {K L : ℝ} {x : Point 2} {q : ℝ → Site} (h : Near K x q) (hKL : K ≤ L) :
    Near L x q := ⟨h.measurable, fun t ht k => (h.close t ht k).trans hKL⟩

/-- The averaged kernel over the scales with weights `P n`. -/
def blend (D : Site → ℝ) (P : ℕ → ℕ → ℝ) (n : ℕ) (x : Point 2) : ℝ :=
  ratio (energy D) (P n) (layer D (ray x))

/-- The limit kernel. -/
def blow (D : Site → ℝ) (P : ℕ → ℕ → ℝ) (U : Ultrafilter ℕ) (x : Point 2) : ℝ :=
  limUnder (U : Filter ℕ) fun n => blend D P n x

variable {D : Site → ℝ} {P : ℕ → ℕ → ℝ} {U : Ultrafilter ℕ} {a K : ℝ} {x : Point 2}

theorem exists_coord (hx : x ≠ 0) : ∃ a, 0 < a ∧ ∃ k, a ≤ |x k| := by
  obtain ⟨k,hk⟩ := Function.ne_iff.1 hx
  exact ⟨|x k|, abs_pos.2 hk, k, le_rfl⟩

theorem Decaying.layer_bounded (h : Decaying D) {q : ℝ → Site} (hx : x ≠ 0) (hq : Near K x q) :
    ∃ M, ∀ i, |layer D q i| ≤ M := by
  obtain ⟨a,ha,hk⟩ := exists_coord hx
  obtain ⟨l,C,-,hC⟩ := h.layer_size ha (le_max_right K 0)
  obtain ⟨M,-,hM⟩ := h.regular.tame_bound fun i => hC i x q hk (hq.mono (le_max_left _ _))
  exact ⟨M,hM⟩

theorem tendsto_half : Tendsto (fun i : ℕ => ((2:ℝ)^i)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

theorem tendsto_blend (h : Decaying D) (hP : Slow (energy D) P) (hU : (U : Filter ℕ) ≤ atTop)
    (hx : x ≠ 0) : Tendsto (fun n => blend D P n x) U (𝓝 (blow D P U x)) := by
  obtain ⟨a,ha,hk⟩ := exists_coord hx
  obtain ⟨l,C,-,hC⟩ := h.layer_size ha zero_le_one
  exact tendsto_nhds_limUnder (hP.limit h.regular hU fun i => hC i x _ hk (near_ray x))

/-- Every rounding of a ray gives the same limit. -/
theorem tendsto_blow (h : Decaying D) (hP : Slow (energy D) P) (hU : (U : Filter ℕ) ≤ atTop)
    (hx : x ≠ 0) {q : ℝ → Site} (hq : Near K x q) :
    Tendsto (fun n => ratio (energy D) (P n) (layer D q)) U (𝓝 (blow D P U x)) := by
  obtain ⟨a,ha,hk⟩ := exists_coord hx
  obtain ⟨l,C,-,hC⟩ := h.layer_close ha (zero_le_one.trans (le_max_right K 1))
  obtain ⟨M,hM⟩ := h.layer_bounded hx hq
  obtain ⟨B,hB⟩ := h.layer_bounded hx (near_ray x)
  have h1 := (hP.null h.regular (a := fun i => layer D q i - layer D (ray x) i) (m := l)
    (e := fun i => C * ((2:ℝ)^i)⁻¹) (by simpa using tendsto_half.const_mul C) fun i => by
      simpa using hC i 0 x x _ _ le_rfl (by positivity) hk (by simp)
        ((near_ray x).mono (le_max_right _ _)) (hq.mono (le_max_left _ _))).mono_left hU
  have h2 := h1.add (tendsto_blend h hP hU hx)
  rw [zero_add] at h2
  refine h2.congr fun n => ?_
  rw [hP.ratio_sub n hM hB, blend, sub_add_cancel]

/-- The averages are equicontinuous up to a vanishing error. -/
theorem blend_close (h : Decaying D) (hP : Slow (energy D) P) (ha : 0 < a) :
    ∃ C, 0 ≤ C ∧ ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ δ (x y : Point 2),
      0 ≤ δ → δ ≤ a/4 → (∃ k, a ≤ |x k|) → (∀ k, |x k - y k| ≤ δ) →
        |blend D P n y - blend D P n x| ≤ C * δ + η n := by
  obtain ⟨l,C,hC,hc⟩ := h.layer_close ha zero_le_one
  obtain ⟨E,hE,hEb⟩ := h.regular.abs_bound
  refine ⟨2*C, by positivity, _, hP.null h.regular
    (a := fun i => C * ((2:ℝ)^i)⁻¹ * energy D (i-l)) (m := l)
    (e := fun i => C * ((2:ℝ)^i)⁻¹) (by simpa using tendsto_half.const_mul C) fun i => ?_, ?_⟩
  · rw [abs_of_nonneg]
    have := (h.regular.pos (i-l)).le
    positivity
  filter_upwards [(hP.delay h.regular l).eventually (ge_mem_nhds (show (1:ℝ) < 2 by norm_num))]
    with n hn δ x y hδ hδa hk hxy
  have hx : x ≠ 0 := by
    rintro rfl
    obtain ⟨k,hk⟩ := hk
    simp only [Pi.zero_apply, abs_zero] at hk
    linarith
  have hy : y ≠ 0 := by
    rintro rfl
    obtain ⟨k,hk⟩ := hk
    have := hxy k
    simp only [Pi.zero_apply, sub_zero] at this
    linarith
  obtain ⟨M,hM⟩ := h.layer_bounded hx (near_ray x)
  obtain ⟨B,hB⟩ := h.layer_bounded hy (near_ray y)
  have hinv i : ((2:ℝ)^i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hb1 i : |C * δ * energy D (i-l)| ≤ C * δ * E := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ C * δ by positivity)]; gcongr; exact hEb _
  have hb2 i : |(-1) * (C * ((2:ℝ)^i)⁻¹ * energy D (i-l))| ≤ C * E := by
    rw [abs_mul, abs_neg, abs_one, one_mul, abs_mul,
      abs_of_nonneg (show 0 ≤ C * ((2:ℝ)^i)⁻¹ by positivity)]
    exact mul_le_mul (mul_le_of_le_one_right hC (hinv i)) (hEb _) (abs_nonneg _) hC
  have h1 := hP.abs_ratio_le n (a := fun i => layer D (ray y) i - layer D (ray x) i)
    (b := fun i => C * δ * energy D (i-l) - (-1) * (C * ((2:ℝ)^i)⁻¹ * energy D (i-l)))
    (B := C * δ * E + C * E) (fun i => (abs_sub _ _).trans (add_le_add (hb1 i) (hb2 i)))
    fun i => (hc i δ x y _ _ hδ hδa hk hxy (near_ray x) (near_ray y)).trans (le_of_eq (by ring))
  rw [hP.ratio_sub n hB hM, hP.ratio_sub n hb1 hb2, ratio_mul_left, ratio_mul_left] at h1
  have h2 := mul_le_mul_of_nonneg_left hn (show 0 ≤ C * δ by positivity)
  unfold blend
  linarith

theorem blow_close (h : Decaying D) (hP : Slow (energy D) P) (hU : (U : Filter ℕ) ≤ atTop)
    (ha : 0 < a) : ∃ C, 0 ≤ C ∧ ∀ δ (x y : Point 2), 0 ≤ δ → δ ≤ a/4 → (∃ k, a ≤ |x k|) →
      (∀ k, |x k - y k| ≤ δ) → |blow D P U y - blow D P U x| ≤ C * δ := by
  obtain ⟨C,hC,η,hη,he⟩ := blend_close h hP ha
  refine ⟨C, hC, fun δ x y hδ hδa hk hxy => ?_⟩
  have hx : x ≠ 0 := by
    rintro rfl
    obtain ⟨k,hk⟩ := hk
    simp only [Pi.zero_apply, abs_zero] at hk
    linarith
  have hy : y ≠ 0 := by
    rintro rfl
    obtain ⟨k,hk⟩ := hk
    have := hxy k
    simp only [Pi.zero_apply, sub_zero] at this
    linarith
  have h1 := ((tendsto_blend h hP hU hy).sub (tendsto_blend h hP hU hx)).abs
  have h2 := (tendsto_const_nhds (x := C * δ)).add (hη.mono_left hU)
  rw [add_zero] at h2
  exact le_of_tendsto_of_tendsto h1 h2 (hU (he.mono fun n hn => hn δ x y hδ hδa hk hxy))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
