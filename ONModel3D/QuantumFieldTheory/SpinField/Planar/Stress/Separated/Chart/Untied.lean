module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Chart.Accuracy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Chart.Nested

/-!
# Configurations with no coordinate ties

Interpolate first in the two high-side parameters per coordinate, then
restrict their bounded polynomials to opposite shifts. A second tensor
interpolation gives the same type of estimate in ordinary coordinates.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Chart

open Critical Metric Filter Function QFTInfra.Foundation OrderedPhase Finset
open scoped Topology


variable {n : ℕ} {a : Spacing} {F : (Fin n → Site) → ℝ} {x : Fin n → Site}
    {y : Config 2 n} {A M q r t : ℝ}

theorem Geometric.opposite_shifts (hy : Wick.Untied y)
    (hF : Geometric a t A q (movingSample a F x (sideDirection y)))
    (hA : 0 ≤ A) (hM : 0 ≤ M) (ht : 0 < t) (hq : 0 < q)
    (hq' : dimensionCost (Side n) * q ≤ 1 / 2)
    (hb : ∀ z, (∀ p, z p ∈ Grid a t) → ‖movingSample a F x (sideDirection y) z‖ ≤ M)
    (hr : r ≤ q * (t / 2)) :
    Geometric a r (2 * A + Fintype.card (Coord n) * (4 * (dimensionCost (Side n) * (M + A))))
      (dimensionCost (Coord n) * q) (sample a F x) := by
  have hq₂ := (le_mul_of_one_le_left hq.le (one_le_dimensionCost (Side n))).trans hq'
  have hrt : r ≤ t := by nlinarith [mul_le_mul_of_nonneg_right hq₂ ht.le]
  intro m hm h z hz
  have hmt := h.trans hrt
  let P := regular a t m (movingSample a F x (sideDirection y)) ∘ opposite
  have hP : Differentiable ℂ P :=
    (regular_differentiable _ _ _ _).comp (opposite_differentiable n)
  have hP' (u : Coord n → ℂ) (hu : ∀ i, ‖u i‖ ≤ 2 * (t / 2)) :
      ‖P u‖ ≤ dimensionCost (Side n) * (M + A) := by
    refine hF.bound hA hq.le hq' hM hb hm hmt (fun p => ?_)
    rw [opposite_norm]
    exact (hu p.1).trans_eq (by ring)
  have hsec := sections_of_bound a hP hP' (s := r) (hrt.trans_eq (by ring))
  have hD := dimensionCost_pos (Side n)
  refine hsec.error_of_approximation (half_pos ht) (by positivity)
    hA hq.le hq₂ hr hm h ?_ hz
  intro u hu
  have hu' (i : Coord n) : u i ∈ Grid a t := ⟨(hu i).1, (hu i).2.trans hrt⟩
  have he := hF m hm hmt _ (opposite_grid hu')
  rw [norm_sub_rev, show movingSample a F x (sideDirection y) (opposite u) = sample a F x u
    by rw [movingSample, translate_opposite hy hu', sample]] at he
  exact he

variable {a₀ : ℕ → Spacing} {F₀ : ℕ → (Fin n → Site) → ℝ} {p : ℝ}

/-- The ordinary grid error decays with any prescribed geometric rate
in some neighborhood of an untied configuration. -/
theorem CutFamily.untied (hc : CutFamily a₀ F₀) (hy : Injective y) (hu : Wick.Untied y)
    (hp : 0 < p) : ∃ U ∈ 𝓝 y, Accuracy a₀ F₀ U p := by
  obtain ⟨δ, R, M, hδ, hR, hM, he⟩ :=
    hc.near (w := fun i : Side n => .axis i.1.2) (S := highSide y) hy (highSide_gap y)
  obtain ⟨s, hs, hsmall⟩ := small_translate (sideDirection y) (half_pos hδ)
  have hD := dimensionCost_pos (Side n)
  obtain ⟨q₁, hq₁, _, hcost₁⟩ := choose_ratio (dimensionCost_pos (Coord n)) hp
  obtain ⟨q, hq, _, hcost⟩ := choose_ratio hD (lt_min hq₁ (by norm_num : (0 : ℝ) < 1 / 2))
  have hq' := (le_mul_of_one_le_left hq.le (one_le_dimensionCost (Side n))).trans
    (hcost.trans (min_le_left _ _))
  have hq'' := (mul_le_mul_of_nonneg_left hq' (dimensionCost_pos (Coord n)).le).trans hcost₁
  obtain ⟨v, hv, hv', hcost'⟩ := choose_ratio hD hq
  let t := min s (v * R)
  have ht : 0 < t := lt_min hs (by positivity)
  have ht' : t ≤ v * R := min_le_right _ _
  have ht'' : t < 2 * R := ht'.trans_lt (mul_lt_mul_of_pos_right
    (hv'.trans_lt (by norm_num)) hR)
  let A := Fintype.card (Side n) * (4 * M)
  have hA : 0 ≤ A := by unfold A; positivity
  let B := 2 * A + Fintype.card (Coord n) * (4 * (dimensionCost (Side n) * (M + A)))
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨closedBall y (δ / 2), closedBall_mem_nhds _ (half_pos hδ), q * (t / 2), B,
    by positivity, hB, ?_⟩
  filter_upwards [he] with k hk
  intro x hx r _ hr
  have hnear (z : Side n → ℂ) (hz : ∀ i, z i ∈ Grid (a₀ k) t) :
      position (a₀ k) ∘ (x + translate (a₀ k) (sideDirection y) z) ∈ closedBall y δ := by
    rw [mem_closedBall]
    have hd := hsmall (a₀ k) x z (fun i => ⟨(hz i).1, (hz i).2.trans (min_le_left _ _)⟩)
    exact (dist_triangle _ _ _).trans ((add_le_add hd (mem_closedBall.mp hx)).trans_eq
      (add_halves _))

  let G := movingSample (a₀ k) (F₀ k) x (sideDirection y)
  have hb (z : Side n → ℂ) (hz : ∀ i, z i ∈ Grid (a₀ k) t) : ‖G z‖ ≤ M := by
    unfold G
    rw [movingSample, Complex.norm_real, Real.norm_eq_abs]
    exact (hk _ (hnear z hz)).1
  have hsec : Sections (a₀ k) t R M G :=
    movingSample_sections ht.le ht'' (fun z hz => (hk _ (hnear z hz)).2)
  have hg : Geometric (a₀ k) t A (dimensionCost (Side n) * v) G :=
    fun _ hm h _ hz => hsec.error hR hM hv.le hv' ht' hm h hz
  have hG := hg.mono hA (by positivity) le_rfl hcost'
  exact (hG.opposite_shifts hu hA hM ht hq (hcost.trans (min_le_right _ _)) hb hr).mono
    hB (mul_pos (dimensionCost_pos _) hq).le le_rfl hq''

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Chart
end
