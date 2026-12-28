module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap.Window

/-!
# Uniform convergence near the points of a word

Convergence along every sequence of sites is uniform near the limit points.
Otherwise a diagonal choice would give a sequence without the right limit.
The cubes of the smeared overlap lie in such a neighborhood.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap

open Critical NonGaussian Scaling MeasureTheory QFTInfra.Foundation Filter
open Critical.Interaction hiding radius
open Stress (position)
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Scaling.Collision (cell)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open scoped Topology

/-- A property of all sequences converging to a point holds nearby. -/
theorem uniform_near {X Y : Type*} [Nonempty X] [PseudoMetricSpace Y] {F : ℕ → X → ℝ}
    {s : ℕ → X → Y} {p : Y} {L : ℝ}
    (hF : ∀ x : ℕ → X, Tendsto (fun j => s j (x j)) (hyperfilter ℕ) (𝓝 p) →
      Tendsto (fun j => F j (x j)) (hyperfilter ℕ) (𝓝 L)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), ∀ x, dist (s j x) p ≤ ε →
      |F j x - L| < δ := by
  classical
  by_contra! hc
  let P (n j : ℕ) : Prop := ∃ x, dist (s j x) p ≤ (1 : ℝ) / (n + 1) ∧ δ ≤ |F j x - L|
  have hP (n : ℕ) : ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), P n j :=
    hc ((1 : ℝ) / (n + 1)) (by positivity)
  let g (j : ℕ) : ℕ := Nat.findGreatest (fun n => P n j) j
  have hg (N : ℕ) : ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), N ≤ g j ∧ P (g j) j := by
    filter_upwards [hP N, hyper_le (eventually_ge_atTop N)] with j hj hN
    exact ⟨Nat.le_findGreatest hN hj, Nat.findGreatest_spec (P := fun n => P n j) hN hj⟩
  let x (j : ℕ) : X := if hj : P (g j) j then hj.choose else Classical.arbitrary X
  have hx : ∀ j, P (g j) j → dist (s j (x j)) p ≤ (1 : ℝ) / (g j + 1) ∧
      δ ≤ |F j (x j) - L| := by
    intro j hj
    simp only [x, dite_eq_left hj]
    exact hj.choose_spec
  have hs : Tendsto (fun j => s j (x j)) (hyperfilter ℕ) (𝓝 p) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    filter_upwards [hg N] with j hj
    refine (hx j hj.2).1.trans_lt (lt_of_le_of_lt ?_ hN)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hj.1)
  have hl := Metric.tendsto_nhds.mp (hF x hs) δ hδ
  obtain ⟨j, h₁, h₂⟩ := (hl.and (hg 0)).exists
  rw [Real.dist_eq] at h₁
  exact h₁.not_ge (hx j h₂.2).2

/-- An average near the limit is near the limit. -/
theorem average_near {X : Type*} {V : Finset X} (hV : V.Nonempty) {F : X → ℝ} {L δ : ℝ}
    (h : ∀ x ∈ V, |F x - L| ≤ δ) : |(V.card : ℝ)⁻¹ * ∑ x ∈ V, F x - L| ≤ δ := by
  have hc : (0 : ℝ) < V.card := by exact_mod_cast hV.card_pos
  have he : (V.card : ℝ)⁻¹ * ∑ x ∈ V, F x - L = (V.card : ℝ)⁻¹ * ∑ x ∈ V, (F x - L) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    field_simp
  rw [he, abs_mul, abs_of_pos (inv_pos.mpr hc), inv_mul_le_iff₀ hc]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h).trans_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]

theorem cell_bounds {r : ℕ} (hr : 0 < r) (p : Point 2) (i : Fin 3) :
    p i * r - 1 < cell (mesh r) p i ∧ (cell (mesh r) p i : ℝ) ≤ p i * r := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have he : p i / (mesh r).val = p i * r := by rw [mesh_val hr, div_inv_eq_mul]
  change p i * r - 1 < (⌊p i / (mesh r).val⌋ : ℝ) ∧ (⌊p i / (mesh r).val⌋ : ℝ) ≤ _
  rw [he]
  exact ⟨Int.sub_one_lt_floor _, Int.floor_le _⟩

/-- Cubes around the cells of points in front of the mirror. -/
theorem placed_near {d P ε : ℝ} (hd : 0 < d) (hP : 0 ≤ P) (hε : 0 < ε) :
    ∃ (κ : ℝ) (K : ℕ), 0 < κ ∧ κ ≤ ε ∧ 2 ≤ K ∧ ∀ᶠ r : ℕ in atTop, ∀ p : Point 2, d ≤ p 0 →
      ‖p‖ ≤ P → Placed K r ⌊κ * r⌋₊ (cell (mesh r) p) ∧ ∀ v ∈ box ⌊κ * r⌋₊,
        dist (position (mesh r) (cell (mesh r) p + v)) p ≤ ε := by
  let κ := min (min 1 (ε / 2)) (d / 4)
  have hκ : 0 < κ := by positivity
  have h₁ : κ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : κ ≤ ε / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have h₃ : κ ≤ d / 4 := min_le_right _ _
  obtain ⟨K, hK⟩ := exists_nat_ge (2 / κ + (P + 3) + 2 / d)
  have hk₁ : 2 / κ ≤ K := le_trans (by have : 0 < 2 / d := by positivity
                                       linarith) hK
  have hk₂ : P + 3 ≤ K := le_trans (by have : 0 < 2 / d := by positivity
                                       have : 0 < 2 / κ := by positivity
                                       linarith) hK
  have hk₃ : 2 / d ≤ K := le_trans (by have : 0 < 2 / κ := by positivity
                                       linarith) hK
  refine ⟨κ, K, hκ, h₂.trans (by linarith), ?_, ?_⟩
  · have : (2 : ℝ) ≤ K := by linarith
    exact_mod_cast this
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 / κ + 4 / d + 2 / ε),
    eventually_gt_atTop 0] with r hr hr₀ p hp hpP
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr₀
  have hp₁ : 0 < 2 / κ := by positivity
  have hp₂ : 0 < 4 / d := by positivity
  have hp₃ : 0 < 2 / ε := by positivity
  have hr₁ : 2 ≤ κ * r := by
    have := mul_le_mul_of_nonneg_left (show 2 / κ ≤ (r : ℝ) by linarith) hκ.le
    rwa [mul_div_cancel₀ _ hκ.ne'] at this
  have hr₂ : 4 ≤ d * r := by
    have := mul_le_mul_of_nonneg_left (show 4 / d ≤ (r : ℝ) by linarith) hd.le
    rwa [mul_div_cancel₀ _ hd.ne'] at this
  have hr₃ : 2 ≤ ε * r := by
    have := mul_le_mul_of_nonneg_left (show 2 / ε ≤ (r : ℝ) by linarith) hε.le
    rwa [mul_div_cancel₀ _ hε.ne'] at this
  set ρ := ⌊κ * r⌋₊ with hρ
  have hρ₁ : (ρ : ℝ) ≤ κ * r := Nat.floor_le (by positivity)
  have hρ₂ : κ * r / 2 ≤ ρ := by
    have := Nat.lt_floor_add_one (κ * r)
    rw [← hρ] at this
    linarith
  have hv {v : Site} (hv : v ∈ box ρ) (i : Fin 3) : |(v i : ℝ)| ≤ κ * r := by
    have h := (box_mem_iff _ _).mp hv i
    refine le_trans (abs_le.mpr ⟨?_, ?_⟩) hρ₁
    · exact_mod_cast h.1
    · exact_mod_cast h.2
  have hpi (i : Fin 3) : |p i| ≤ P := (norm_le_pi_norm p i).trans hpP
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · have h := mul_le_mul hk₁ hρ₂ (by positivity) (Nat.cast_nonneg K)
    have he : 2 / κ * (κ * r / 2) = r := by field_simp
    rw [he] at h
    exact_mod_cast h
  · intro v hv'
    rw [box_mem_iff]
    intro i
    obtain ⟨a₁, a₂⟩ := cell_bounds hr₀ p i
    obtain ⟨b₁, b₂⟩ := abs_le.mp (hv hv' i)
    obtain ⟨c₁, c₂⟩ := abs_le.mp (hpi i)
    have e₁ : κ * r ≤ r := mul_le_of_le_one_left hr'.le h₁
    have e₂ : p i * r ≤ P * r := mul_le_mul_of_nonneg_right c₂ hr'.le
    have e₃ : -P * r ≤ p i * r := mul_le_mul_of_nonneg_right c₁ hr'.le
    have e₄ : (P + 3) * r ≤ K * r := mul_le_mul_of_nonneg_right hk₂ hr'.le
    have e₅ : (1 : ℝ) ≤ r := by exact_mod_cast hr₀
    constructor
    · have : -((K * r : ℕ) : ℝ) ≤ ((cell (mesh r) p i + v i : ℤ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast this
    · have : ((cell (mesh r) p i + v i : ℤ) : ℝ) ≤ ((K * r : ℕ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast this
  · intro v hv'
    obtain ⟨a₁, -⟩ := cell_bounds hr₀ p 0
    obtain ⟨b₁, -⟩ := abs_le.mp (hv hv' 0)
    have e₁ : d * r ≤ p 0 * r := mul_le_mul_of_nonneg_right hp hr'.le
    have e₂ : κ * r ≤ d / 4 * r := mul_le_mul_of_nonneg_right h₃ hr'.le
    have e₃ : d * r / 2 ≤ (cell (mesh r) p 0 : ℝ) + v 0 := by linarith
    have h := mul_le_mul hk₃ e₃ (by positivity) (Nat.cast_nonneg K)
    have he : 2 / d * (d * r / 2) = r := by field_simp
    rw [he] at h
    have : ((r : ℤ) : ℝ) ≤ ((K * (cell (mesh r) p + v) 0 : ℤ) : ℝ) := by
      push_cast [Pi.add_apply]
      exact h
    exact_mod_cast this
  · intro v hv'
    refine (dist_pi_le_iff hε.le).mpr fun i => ?_
    obtain ⟨a₁, a₂⟩ := cell_bounds hr₀ p i
    obtain ⟨b₁, b₂⟩ := abs_le.mp (hv hv' i)
    have e₁ : κ * r ≤ ε / 2 * r := mul_le_mul_of_nonneg_right h₂ hr'.le
    have he : position (mesh r) (cell (mesh r) p + v) i - p i =
        ((cell (mesh r) p i : ℝ) + v i - p i * r) / r := by
      change (mesh r).val * (((cell (mesh r) p + v) i : ℤ) : ℝ) - p i = _
      rw [mesh_val hr₀, Pi.add_apply]
      push_cast
      field_simp
    rw [Real.dist_eq, he, abs_div, abs_of_pos hr', div_le_iff₀ hr', abs_le]
    constructor <;> linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap
end
