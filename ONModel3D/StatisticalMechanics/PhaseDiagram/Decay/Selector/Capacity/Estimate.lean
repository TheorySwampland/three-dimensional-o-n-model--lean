module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Capacity.Cost

/-! Sum the hit bound with the double-label normalization. At fixed mesh its
only remaining lattice input is the Riemann sum of the opposite cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Capacity

open Finset MeasureTheory Filter
open Fat
open Mass (Space)
open Mark
open scoped Classical ENNReal Topology

variable {α δ κ : ℝ} {a g b D : ℕ}

/-- The pointwise capacity estimate, with the normalization and the displacement error. -/
theorem normalize (hα : 0 < α) (hδ : 0 < δ) (ha : 1 ≤ a) (hg : 2 * a ≤ g)
    {c d L X Y F : ℝ} (hd : 0 < d) (hc : c ≤ (1 + δ) * α) (hX : 0 ≤ X) (hL : L ≤ X)
    (hY : side g ^ 6 * X ≤ (1 + δ) ^ 2 * Y)
    (hF : F / d ≤ c * ((1 + δ) * (√(width a) / Real.log (1 / width a)) * X) +
      δ * α * (√(width a) / Real.log (1 / width a)) * L) :
    F ≤ factor α a * (count g a * (d * ((1 + δ) ^ 5 * α ^ 2 * Y / side g ^ 3))) := by
  let W := √(width a) / Real.log (1 / width a)
  have hs := side_pos g
  have hf := factor_pos hα ha
  have hn := count_pos g a
  have hw : W = factor α a * count g a * side g ^ 3 * α := normalization hα ha hg
  have hW : 0 < W := by rw [hw]; positivity
  have h1 : F / d ≤ (1 + δ) ^ 3 * α * W * X := by
    refine hF.trans ((add_le_add (mul_le_mul_of_nonneg_right hc
      (by positivity : 0 ≤ (1 + δ) * W * X))
      (mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ δ * α * W))).trans ?_)
    have h2 : (1 + δ) ^ 2 + δ ≤ (1 + δ) ^ 3 := by nlinarith [show 0 ≤ δ ^ 3 by positivity]
    calc
      _ = ((1 + δ) ^ 2 + δ) * (α * W * X) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq (by ring)
  refine (div_le_div_iff_of_pos_right hd).mp (h1.trans ?_)
  rw [hw]
  let A := (1 + δ) ^ 3 * α ^ 2 * factor α a * count g a / side g ^ 3
  have hA : 0 ≤ A := by unfold A; positivity
  calc
    _ = A * (side g ^ 6 * X) := by unfold A; field_simp
    _ ≤ A * ((1 + δ) ^ 2 * Y) := mul_le_mul_of_nonneg_left hY hA
    _ = factor α a * (count g a * (d * ((1 + δ) ^ 5 * α ^ 2 * Y / side g ^ 3))) / d := by
      unfold A
      field_simp

theorem cost_sum_le (hα : 0 < α) (hδ : 0 < δ) {d F Y : ℝ} (hd : 0 < d) (hY : 0 ≤ Y)
    (hF : F ≤ (1 + δ) * side g ^ 3) :
    d * ((1 + δ) ^ 5 * α ^ 2 * Y / side g ^ 3) * (F / d) ≤ (1 + δ) ^ 6 * α ^ 2 * Y := by
  have hs := side_pos g
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hF hd.le)
    (by positivity : 0 ≤ d * ((1 + δ) ^ 5 * α ^ 2 * Y / side g ^ 3))).trans_eq ?_
  field_simp

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {i j : Fin N} {U : Finset Cell} {g₀ : ℕ} {L : Filter (ℕ × ℕ)}

theorem event_fill (hL : L ≤ State.lattice) (D g : ℕ) (hδ : 0 < δ) :
    ∀ᶠ A in L, ∀ x ∈ cube D g, fill D g x A.1 ≤ (1 + δ) * side g ^ 3 :=
  (State.lattice_radius.mono_left hL).eventually
    ((eventually_all_finset _).mpr fun _ hx => fill_le hx hδ)

/-- The estimate at each level, first on all cells of the fixed region. -/
theorem signal_bound (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hh : Hit.TubeBound h i j) (hL : L ≤ State.lattice)
    (hc : Tendsto (fun A => Chain.coefficient i j ν A.1) L (𝓝 α))
    (hα : 0 < α) (hδ : 0 < δ) (hκ : 0 < κ)
    (hb : b ≤ g₀) (hU : U ⊆ half D b g₀) :
    ∀ᶠ a : ℕ in atTop, ∀ g, 2 * a ≤ g → ∀ᶠ A in L,
      signal (board h hij D A.1 A.2 g) α κ g a (refine_cells g₀ g U) ≤
        (1 + δ) ^ 6 * α ^ 2 * (core_square g₀ U).toReal := by
  have hs := side_pos b
  have hl : Tendsto (fun a => 6 * length a) atTop (𝓝 0) := by
    simpa only [mul_zero, side, length] using tendsto_side.const_mul 6
  have h1 : α < (1 + δ) * α := by nlinarith
  filter_upwards [thin_tubes h hij hα hδ hh D b, hl.eventually (ge_mem_nhds (mul_pos hδ hs)),
    eventually_ge_atTop g₀, eventually_ge_atTop 1] with a ht hsmall ha ha' g hg
  have hbg : b ≤ g := by omega
  have hgg : g₀ ≤ g := by omega
  filter_upwards [(ht g hg hbg).filter_mono hL, hc.eventually (ge_mem_nhds h1),
    event_fill hL D g hδ] with A hit hA hfill
  let B := board h hij D A.1 A.2 g
  let P := refine_cells g₀ g U
  let d := double i j ν A.1
  let F (x x' : Cell) := d * ((1 + δ) ^ 5 * α ^ 2 * (bond g x x').toReal / side g ^ 3)
  have hd : 0 < d := (Growth.profile h hij).double_pos _
  have h2 (x) (hx : x ∈ P) : tube g a x ⊆ half D b g := tube_half hb hgg ha hU hx
  have h3 (x) (hx : x ∈ P) : x ∈ half D b g := h2 x hx self_mem_tube
  have h4 (x) (hx : x ∈ P) (x') (hx' : x' ∈ P) (y) (hy : y ∈ B.sites) :
      B.cost (mirror x') y * (B.kernel y).real (meets A.2 (sites B g a x)) ≤
        factor α a * (count g a * F x x') * B.cost (mirror x') y := by
    by_cases hzero : B.cost (mirror x') y = 0
    · rw [hzero, zero_mul, mul_zero]
    have hr := cost_room h hij hzero
    have hsep := separation hbg hg (h2 x hx) (h3 x' hx') hr
    have h5 := pow_le_pow_left₀ (by positivity) (inv_anti₀ (hs.trans_le hsep.2) hsep.1) 2
    have h6 := bond_compare hbg hg (h2 x hx) (h3 x' hx') hr hδ hsmall
    rw [mul_comm (B.cost _ _)]
    exact mul_le_mul_of_nonneg_right (normalize hα hδ ha' hg hd hA (sq_nonneg _) h5 h6
      (hit x x' (h2 x hx) (h3 x' hx') y hy hzero)) (B.nonneg _ _)
  refine (signal_le B hα hκ (cover U ha g) F h4 (factor_pos hα ha')).trans ?_
  rw [← sum_bond_real hb hgg hU, mul_sum]
  refine sum_le_sum fun x hx => ?_
  rw [mul_sum]
  refine sum_le_sum fun x' hx' => ?_
  rw [sum_cost]
  exact cost_sum_le hα hδ hd ENNReal.toReal_nonneg
    (hfill _ (mirror_cube (mem_filter.mp (h3 x' hx')).1))

/-- The hit upper bound for the mean weight in the finite Reading. -/
theorem hit_upper (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hh : Hit.TubeBound h i j) (hL : L ≤ State.lattice)
    (hc : Tendsto (fun A => Chain.coefficient i j ν A.1) L (𝓝 α))
    (hα : 0 < α) (hb : b ≤ g₀) (hU : U ⊆ half D b g₀)
    (k : ℕ) (hk : 0 < k) (κ ε : ℝ) (hκ : 0 < κ) (hε : 0 < ε) :
    ∀ᶠ t in refineLimit, ∀ᶠ A in L, (reading h hij hα D g₀ U k t A).hit κ ≤
      α ^ 2 * (core_square g₀ U).toReal + ε := by
  let X := (core_square g₀ U).toReal
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (1 + δ) ^ 6 * α ^ 2 * X ≤ α ^ 2 * X + ε :=
    eventually_nhdsWithin_of_eventually_nhds
      ((show Continuous (fun δ => (1 + δ) ^ 6 * α ^ 2 * X) by fun_prop).continuousAt
        (ge_mem_nhds (by simpa using lt_add_of_pos_right (α ^ 2 * X) hε)))
  obtain ⟨δ, h2, hδ⟩ := (h1.and self_mem_nhdsWithin).exists
  have h3 := signal_bound h hij hh hL hc hα hδ hκ hb hU
  have h4 : ∀ᶠ t in refineLimit, ∀ i : Fin k, ∀ᶠ A in L,
      signal (board h hij D A.1 A.2 t.g) α κ t.g (t.level k i) (refine_cells g₀ t.g U) ≤
        (1 + δ) ^ 6 * α ^ 2 * X := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [(tendsto_level i).eventually h3, fine k] with t ht hg
    exact ht t.g (by have := (t.interval i).2; omega)
  filter_upwards [h4] with t ht
  filter_upwards [eventually_all.mpr ht] with A hA
  rw [reading, hit_eq _ _ hκ]
  exact Law.avg_le hk fun i => ((signal_mono _ hα hκ _ _ (t.cells_sub k g₀ U)).trans (hA i)).trans h2

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Capacity
end
