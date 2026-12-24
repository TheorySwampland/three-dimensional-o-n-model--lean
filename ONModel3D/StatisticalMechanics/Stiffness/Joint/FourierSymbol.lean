module

public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Result
import ONModel3D.StatisticalMechanics.Stiffness.Vanish.Spread
import ONModel3D.StatisticalMechanics.Stiffness.Isotropy.Kernel
import ONModel3D.StatisticalMechanics.Stiffness.Spin.SmallScale
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The twist symbol of a phase compared with its value on conserved fields. The
longitudinal part is written with the lattice momentum, so it drops out for a field
without lattice divergence. The remainder is small at small momenta and bounded on
the zone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint.Transverse

open Filter MeasureTheory
open scoped Topology

variable {N : ℕ+} {β ρ : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N}

/-- The longitudinal part with the lattice momentum in the first index. -/
def longitudinal (i j : Fin 3) (k : Momentum) : ℝ :=
  2 * Real.sin (k i / 2) * k j / momentumSq k

/-- The difference between a symbol and its value on conserved fields. -/
def defect (ρ : ℝ) (F : Momentum → ℂ) (i j : Fin 3) (k : Momentum) : ℂ :=
  F k - ((ρ * (if i = j then 1 else 0) : ℝ) : ℂ) + ((ρ * longitudinal i j k : ℝ) : ℂ)

theorem abs_mul_le_momentumSq (i j : Fin 3) (k : Momentum) : |k i| * |k j| ≤ momentumSq k := by
  have h1 := Spin.sq_le_momentumSq k i
  have h2 := Spin.sq_le_momentumSq k j
  rw [← sq_abs] at h1 h2
  nlinarith only [h1, h2, sq_nonneg (|k i| - |k j|)]

theorem abs_longitudinal_le (i j : Fin 3) (k : Momentum) : |longitudinal i j k| ≤ 1 := by
  have h0 := Spin.momentumSq_nonneg k
  rw [longitudinal, abs_div, abs_of_nonneg h0]
  refine div_le_one_of_le₀ (le_trans ?_ (abs_mul_le_momentumSq i j k)) h0
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have h : |Real.sin (k i / 2)| ≤ |k i / 2| := Real.abs_sin_le_abs
  rw [abs_mul, abs_two]
  rw [abs_div, abs_two] at h
  linarith only [h]

/-- The lattice momentum has a cubic error, so the two longitudinal parts agree at
small momenta. -/
theorem abs_longitudinal_sub_le {i j : Fin 3} {k : Momentum} (hk : ∀ l, |k l| ≤ 1) :
    |longitudinal i j k - k i * k j / momentumSq k| ≤ |k i| := by
  have h0 := Spin.momentumSq_nonneg k
  rw [longitudinal, ← sub_div, ← sub_mul, abs_div, abs_of_nonneg h0]
  refine div_le_of_le_mul₀ h0 (abs_nonneg _) ?_
  have hx : |k i / 2| ≤ 1 := by
    rw [abs_div, abs_two]
    linarith only [hk i, abs_nonneg (k i)]
  have h1 := Real.sin_bound hx
  have h2 : |2 * Real.sin (k i / 2) - k i| ≤ |k i| ^ 2 := by
    have ha : |k i / 2| = |k i| / 2 := by rw [abs_div, abs_two]
    have h3 : |(k i / 2) ^ 3 / 6| = |k i| ^ 3 / 48 := by
      rw [abs_div, abs_pow, ha, abs_of_pos (by norm_num : (0:ℝ) < 6)]
      ring
    have h4 : 2 * Real.sin (k i / 2) - k i = 2 * (Real.sin (k i / 2) - (k i / 2 - (k i / 2) ^ 3 / 6)) -
        2 * ((k i / 2) ^ 3 / 6) := by ring
    rw [h4]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_two, h3]
    rw [ha] at h1
    have h5 := abs_nonneg (k i)
    have h6 := hk i
    have h7 : |k i| ^ 3 ≤ |k i| ^ 2 := pow_le_pow_of_le_one h5 h6 (by norm_num)
    have h8 : |k i| ^ 4 ≤ |k i| ^ 2 := pow_le_pow_of_le_one h5 h6 (by norm_num)
    nlinarith only [h1, h7, h8, sq_nonneg |k i|]
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right h2 (abs_nonneg (k j))).trans ?_
  rw [sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_mul_le_momentumSq i j k) (abs_nonneg _)

theorem tendsto_defect {F : Momentum → ℂ} {i j : Fin 3}
    (h : Tendsto (fun k => F k -
      (ρ * ((if i = j then 1 else 0) - k i * k j / momentumSq k) : ℝ)) (𝓝[≠] 0) (𝓝 0)) :
    Tendsto (defect ρ F i j) (𝓝[≠] 0) (𝓝 0) := by
  have hz : Tendsto (fun k : Momentum => |ρ| * |k i|) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous fun k : Momentum => |ρ| * |k i| := by fun_prop
    exact (hc.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have hu : ∀ᶠ k : Momentum in 𝓝[≠] 0, ∀ l, |k l| ≤ 1 := by
    refine nhdsWithin_le_nhds ?_
    filter_upwards [Metric.ball_mem_nhds (0 : Momentum) one_pos] with k hk l
    rw [Metric.mem_ball, dist_zero_right] at hk
    exact (norm_le_pi_norm k l).trans hk.le
  have hs : Tendsto (fun k => ((ρ * (longitudinal i j k - k i * k j / momentumSq k) : ℝ) : ℂ))
      (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hz
    filter_upwards [hu] with k hk
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_longitudinal_sub_le hk) (abs_nonneg _)
  have ha := h.add hs
  rw [add_zero] at ha
  refine ha.congr fun k => ?_
  rw [defect]
  push_cast
  ring

/-- The twist symbols of a phase with small defect at small momenta. -/
theorem exists_symbols (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T)
    (hρ : HasResponse β ν T T ρ) : ∃ F : Fin 3 → Fin 3 → Momentum → ℂ,
      (∀ i j, HasSymbol (twist β ν T T i j) (midpoint i j) (F i j)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧ ∀ i j, ∀ k ∈ zone, k ≠ 0 →
        ‖defect ρ (F i j) i j k‖ ≤ ε + M * ∑ l, (1 - Real.cos (k l)) := by
  let F := twistSymbol β ν T T
  have hF := hasSymbol_twistSymbol hβ hν hT hT
  refine ⟨F, fun i j => (hF i j).1, fun ε hε => ?_⟩
  have h (i j : Fin 3) : ∃ M : ℝ, 0 ≤ M ∧ ∀ k ∈ zone, k ≠ 0 →
      ‖defect ρ (F i j) i j k‖ ≤ ε + M * ∑ l, (1 - Real.cos (k l)) := by
    obtain ⟨G, hG, hl⟩ := hρ i j
    have hn : ∀ᶠ k : Momentum in 𝓝[≠] 0, G k = F i j k := by
      have hz : interior zone ∈ 𝓝 (0 : Momentum) := by
        refine isOpen_interior.mem_nhds ?_
        change (0 : Momentum) ∈ interior (Ward.cube 3)
        rw [Ward.interior_cube]
        exact fun _ _ => ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩
      filter_upwards [nhdsWithin_le_nhds hz, self_mem_nhdsWithin] with k hk h0
      exact Ward.symbol_unique hG (hF i j).1 hk h0
    have ht := tendsto_defect (hl.congr' (hn.mono fun k hk => by rw [hk]))
    obtain ⟨C, hC⟩ := (hF i j).2.bound
    simp only [pow_zero, one_mul] at hC
    obtain ⟨δ, hδ, hs⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (ht.eventually (Metric.closedBall_mem_nhds (0 : ℂ) hε)))
    let B := |C| + 2 * |ρ|
    refine ⟨25 * B / δ ^ 2, by positivity, fun k hk h0 => ?_⟩
    have hp : 0 ≤ ∑ l, (1 - Real.cos (k l)) :=
      Finset.sum_nonneg fun l _ => sub_nonneg.mpr (Real.cos_le_one _)
    rcases lt_or_ge ‖k‖ δ with hk' | hk'
    · have := hs (by rwa [dist_zero_right]) h0
      rw [dist_zero_right] at this
      exact this.trans (le_add_of_nonneg_right (by positivity))
    · have hq : ‖k‖ ^ 2 ≤ 25 * ∑ l, (1 - Real.cos (k l)) := by
        refine (Twist.norm_sq_le_momentumSq k).trans ?_
        rw [momentumSq, Finset.mul_sum]
        refine Finset.sum_le_sum fun l _ => Vanish.sq_le_cos ?_
        exact (abs_le.mpr ⟨hk.1 l, hk.2 l⟩).trans (by linarith)
      have hb : ‖defect ρ (F i j) i j k‖ ≤ B := by
        rw [defect]
        refine (norm_add_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
        rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
          abs_mul]
        have h1 : |ρ| * |if i = j then (1:ℝ) else 0| ≤ |ρ| :=
          mul_le_of_le_one_right (abs_nonneg _) (by split_ifs <;> simp)
        have h2 : |ρ| * |longitudinal i j k| ≤ |ρ| :=
          mul_le_of_le_one_right (abs_nonneg _) (abs_longitudinal_le i j k)
        have h3 := (hC k hk h0).trans (le_abs_self C)
        dsimp only [B]
        linarith only [h1, h2, h3]
      refine hb.trans (le_add_of_nonneg_of_le hε.le ?_)
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have h4 : δ ^ 2 ≤ ‖k‖ ^ 2 := pow_le_pow_left₀ hδ.le hk' 2
      have h5 : 0 ≤ B := by positivity
      nlinarith only [mul_le_mul_of_nonneg_left (h4.trans hq) h5]
  choose M hM H using h
  refine ⟨∑ i, ∑ j, M i j, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hM i j,
    fun i j k hk h0 => (H i j k hk h0).trans (add_le_add_right (mul_le_mul_of_nonneg_right ?_ ?_) _)⟩
  · exact (Finset.single_le_sum (f := fun j => M i j) (fun j _ => hM i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, M i j)
        (fun i _ => Finset.sum_nonneg fun j _ => hM i j) (Finset.mem_univ i))
  · exact Finset.sum_nonneg fun l _ => sub_nonneg.mpr (Real.cos_le_one _)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint.Transverse
end
