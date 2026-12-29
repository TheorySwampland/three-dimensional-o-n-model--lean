module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Gain
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite families of actual radial observations and their increments in logarithmic time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial

open Critical Filter MeasureTheory Set
open scoped Topology

/-- All coordinates are measured in the same probe unit at the indicated spacing. -/
def observation (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (p : RealTest) {ι : Type} [Fintype ι] (D : ι → Separate.Test) (s : ℝ) : ι → ℝ :=
  fun i => measurement ν S p (D i) (spacing s)

/-- The change over one logarithmic interval. -/
def jump (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (p : RealTest) {ι : Type} [Fintype ι] (D : ι → Separate.Test) (ℓ s : ℝ) : ι → ℝ :=
  observation ν S p D (s + ℓ) - observation ν S p D s

private theorem step_slope {G : ℝ → ℝ} {ℓ s : ℝ} (hℓ : 0 < ℓ)
    (hG : ∀ t ∈ Icc s (s + ℓ), DifferentiableAt ℝ G t) :
    ∃ t ∈ Ioo s (s + ℓ), G (s + ℓ) - G s = ℓ * deriv G t := by
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope G (lt_add_of_pos_right s hℓ)
    (fun t ht => (hG t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hG t (Ioo_subset_Icc_self ht)).differentiableWithinAt)
  rw [add_sub_cancel_left] at he
  exact ⟨t, ht, ((eq_div_iff hℓ.ne').mp he).symm.trans (mul_comm _ _)⟩

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {ι : Type} [Fintype ι] {H : ℝ → ℝ} {ℓ β : ℝ}

/-- The envelope at the starting time bounds every coordinate of the jump. -/
theorem jump_bound (hℓ : 0 < ℓ) (hβ : 0 < β) (hH : Envelope H ℓ)
    (hv : ∀ i, Bound H β (measurement ν S p i ∘ spacing)) (D : ι → Separate.Test) :
    ∃ C > (0 : ℝ), ∀ᶠ s : ℝ in atTop, ‖jump ν S p D ℓ s‖ ≤ C * (H s + error β s) := by
  classical
  choose c hc hd using fun i => hv (D i)
  obtain ⟨K, hK, hcmp⟩ := hH.compare
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp (eventually_all.mpr hd)
  let A := 1 + ∑ i, c i
  have hA : 0 < A := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => hc i)
  let C := ℓ * A * K
  have hC : 0 < C := mul_pos (mul_pos hℓ hA) (zero_lt_one.trans_le hK)
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_ge_atTop t₀, hcmp] with s hs hst hcap
  have hcost (t : ℝ) : 0 ≤ H t + error β t := add_nonneg (hH.nonneg t) (error_pos _ _).le
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC.le (hcost s))).mpr fun i => ?_
  let G := measurement ν S p (D i) ∘ spacing
  obtain ⟨t, ht, he⟩ := step_slope (G := G) hℓ
    (fun t ht => (ht₀ t (hst.trans ht.1) i).1)
  have herr : error β t ≤ K * error β s :=
    (error_antitone hβ hs (hs.trans ht.1.le) ht.1.le).trans
      (le_mul_of_one_le_left (error_pos _ _).le hK)
  have hrate : H t + error β t ≤ K * (H s + error β s) := by
    rw [mul_add]
    exact add_le_add (hcap t (Ioo_subset_Icc_self ht)).2 herr
  have hci : c i ≤ A :=
    (Finset.single_le_sum (fun j _ => hc j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  change ‖G (s + ℓ) - G s‖ ≤ C * (H s + error β s)
  rw [he, Real.norm_eq_abs, abs_mul, abs_of_pos hℓ]
  calc
    _ ≤ ℓ * (c i * (H t + error β t)) :=
      mul_le_mul_of_nonneg_left (ht₀ t (hst.trans ht.1.le) i).2 hℓ.le
    _ ≤ ℓ * (A * (K * (H s + error β s))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hci hrate (hcost t) hA.le) hℓ.le
    _ = _ := by unfold C; ring

/-- A common rescaled derivative limit along every bounded moving offset
gives a rescaled jump limit along the same offsets. -/
theorem jump_limit (hℓ : 0 < ℓ)
    (hv : ∀ i, Bound H β (measurement ν S p i ∘ spacing)) (D : ι → Separate.Test)
    {s : ℕ → ℝ} {b : ℝ → ℝ} {v : ι → ℝ} (hs : Tendsto s atTop atTop)
    (hderiv : ∀ u : ℕ → ℝ, (∃ C : ℝ, ∀ n, |u n| ≤ C) → ∀ i,
      Tendsto (fun n => deriv (measurement ν S p (D i) ∘ spacing) (s n + u n) / b (s n))
        atTop (𝓝 (v i)))
    (u : ℕ → ℝ) (hu : ∃ C : ℝ, ∀ n, |u n| ≤ C) :
    Tendsto (fun n => (b (s n))⁻¹ • jump ν S p D ℓ (s n + u n)) atTop (𝓝 (ℓ • v)) := by
  classical
  obtain ⟨C, hC⟩ := hu
  have hu' : Tendsto (fun n => s n + u n) atTop atTop := by
    refine tendsto_atTop.mpr fun t => ?_
    filter_upwards [hs.eventually_ge_atTop (t + C)] with n hn
    have hmin := (abs_le.mp (hC n)).1
    linarith only [hn, hmin]
  apply tendsto_pi_nhds.mpr
  intro i
  let G := measurement ν S p (D i) ∘ spacing
  obtain ⟨_, _, hd⟩ := hv (D i)
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp hd
  have he : ∀ᶠ n in atTop, ∃ t ∈ Ioo (s n + u n) (s n + u n + ℓ),
      G (s n + u n + ℓ) - G (s n + u n) = ℓ * deriv G t := by
    filter_upwards [hu'.eventually_ge_atTop t₀] with n hn
    exact step_slope hℓ (fun t ht => (ht₀ t (hn.trans ht.1)).1)
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  choose t ht heq using hN
  let w (n : ℕ) : ℝ := if hn : N ≤ n then t n hn - s n else u n
  have hw : ∀ n, |w n| ≤ C + ℓ := by
    intro n
    by_cases hn : N ≤ n
    · simp only [w, dite_eq_left hn]
      obtain ⟨h₁, h₂⟩ := ht n hn
      obtain ⟨h₃, h₄⟩ := abs_le.mp (hC n)
      exact abs_le.mpr ⟨by linarith only [hℓ, h₁, h₃], by linarith only [h₂, h₄]⟩
    simp only [w, dite_eq_right hn]
    exact (hC n).trans (le_add_of_nonneg_right hℓ.le)
  have hlim := (hderiv w ⟨C + ℓ, hw⟩ i).const_mul ℓ
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  change ℓ * (deriv G (s n + w n) / b (s n)) =
    (b (s n))⁻¹ * (G (s n + u n + ℓ) - G (s n + u n))
  simp only [w, dite_eq_left hn]
  rw [show s n + (t n hn - s n) = t n hn by ring, heq n hn, div_eq_mul_inv]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial
end
