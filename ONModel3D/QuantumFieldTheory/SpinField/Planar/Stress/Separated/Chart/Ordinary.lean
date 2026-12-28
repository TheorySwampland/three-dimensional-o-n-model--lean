module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Chart.Geometric
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Chart.Step

/-!
# Ordinary lattice coordinates

The tensor interpolant uses one variable for each point and spatial
coordinate. Flattening this index identifies the grid data with the
nodal values in a local chart.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Chart

open Critical Metric Finset Function QFTInfra.Foundation Difference


/-- A point index and an axis. -/
abbrev Coord (n : ℕ) := Fin n × Fin 3

variable {n : ℕ} {a : Spacing} {s R M q A : ℝ}

/-- Integer lattice displacement specified by complex grid coordinates. -/
def displacement (a : Spacing) (z : Coord n → ℂ) : Fin n → Site :=
  fun i d => index a (z (i, d))

/-- The original lattice function in the centered, rescaled coordinates. -/
def sample (a : Spacing) (F : (Fin n → Site) → ℝ) (x : Fin n → Site)
    (z : Coord n → ℂ) : ℂ := (F (x + displacement a z) : ℂ)

/-- Point and spatial indices combined into a single tensor index. -/
def flatten (z : ComplexConfig 2 n) : Coord n → ℂ := fun p => z p.1 p.2

theorem flatten_differentiable (n : ℕ) :
    Differentiable ℂ (flatten (n := n)) := by
  refine differentiable_pi.mpr fun p => ?_
  have h1 : Differentiable ℂ (fun z : ComplexConfig 2 n => z p.1) := differentiable_apply _
  have h2 : Differentiable ℂ (fun z : Fin 3 → ℂ => z p.2) := differentiable_apply _
  exact h2.comp h1

theorem flatten_norm (z : ComplexConfig 2 n) (p : Coord n) : ‖flatten z p‖ ≤ ‖z‖ :=
  (norm_le_pi_norm (z p.1) p.2).trans (norm_le_pi_norm z p.1)

theorem flatten_offset (a : Spacing) (v : Fin n → Site) (p : Coord n) :
    flatten (offsetPoint a v) p = scaled a (v p.1 p.2) := by
  simp [flatten, offsetPoint, scaled, mul_comm]

theorem displacement_offset (a : Spacing) (v : Fin n → Site) :
    displacement a (flatten (offsetPoint a v)) = v := by
  funext i d
  rw [displacement, flatten_offset, index_scaled]

theorem displacement_dist (x : Fin n → Site) {z : Coord n → ℂ} (hs : 0 ≤ s)
    (hz : ∀ i, z i ∈ Grid a s) :
    dist (position a ∘ (x + displacement a z)) (position a ∘ x) ≤ s := by
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg hs]
  intro i
  rw [pi_norm_le_iff_of_nonneg hs]
  intro d
  simp only [Pi.sub_apply, comp_apply, position, Pi.add_apply, Int.cast_add, mul_add,
    add_sub_cancel_left, Real.norm_eq_abs]
  rw [mul_comm]
  exact index_bound (hz (i, d))

/-- A bounded entire function gives the same bound on its coordinate disks. -/
theorem sections_of_bound {ι : Type} [Fintype ι] [DecidableEq ι] {P : (ι → ℂ) → ℂ}
    (a : Spacing) (hd : Differentiable ℂ P)
    (hb : ∀ z, (∀ i, ‖z i‖ ≤ 2 * R) → ‖P z‖ ≤ M) (hs : s ≤ 2 * R) :
    Sections a s R M P := by
  intro z hz i
  have hupdate : Differentiable ℂ (fun w => update z i w) := by
    refine differentiable_pi.mpr fun j => ?_
    by_cases h : j = i
    · subst j
      simp only [update_self]
      exact differentiable_id
    simp only [update_of_ne h]
    exact differentiable_const _
  refine ⟨fun w => P (update z i w), (hd.comp hupdate).differentiableOn, ?_, fun _ _ => rfl⟩
  intro w hw
  apply hb
  intro j
  by_cases h : j = i
  · subst j
    rw [update_self]
    simpa only [mem_ball, dist_zero_right] using (mem_ball.mp hw).le
  rw [update_of_ne h]
  exact (hz j).2.trans hs

/-- On an ordinary coordinate grid take the largest admissible degree.
The resulting chart has an exponentially small nodal error. -/
theorem Geometric.hasChart {F : (Fin n → Site) → ℝ} {x : Fin n → Site}
    (hF : Geometric a s A q (sample a F x)) (hA : 0 ≤ A) (hq : 0 ≤ q)
    (hq' : dimensionCost (Coord n) * q ≤ 1 / 2) (hM : 0 ≤ M)
    (hb : ∀ y, (∀ i, y i ∈ Grid a s) → ‖sample a F x y‖ ≤ M) (h : a.val ≤ s) :
    HasChart a F x s (dimensionCost (Coord n) * (M + A))
      (2 * A * Real.exp (-(s * Real.log 2) / a.val)) := by
  let m := ⌊s / a.val⌋₊
  have ha : 0 < a.val := a.property
  have hs := ha.trans_le h
  have hm : 0 < m := Nat.floor_pos.mpr ((one_le_div ha).mpr h)
  have hm' : (m : ℝ) * a.val ≤ s := (le_div_iff₀ ha).mp (Nat.floor_le (by positivity))
  refine ⟨regular a s m (sample a F x) ∘ flatten,
    ((regular_differentiable _ _ _ _).comp (flatten_differentiable n)).differentiableOn, ?_, ?_⟩
  · intro z hz
    rw [mem_ball, dist_zero_right] at hz
    exact hF.bound hA hq hq' hM hb hm hm' (fun p => (flatten_norm z p).trans hz.le)
  intro v hv
  rw [mem_ball, dist_zero_right] at hv
  have hz (p : Coord n) : flatten (offsetPoint a v) p ∈ Grid a s :=
    ⟨by rw [flatten_offset, index_scaled], (flatten_norm _ p).trans hv.le⟩
  have he := hF m hm hm' _ hz
  rw [norm_sub_rev, show sample a F x (flatten (offsetPoint a v)) = (F (x + v) : ℂ)
    by rw [sample, displacement_offset]] at he
  have hq'' := (le_mul_of_one_le_left hq (one_le_dimensionCost (Coord n))).trans hq'
  exact he.trans ((mul_le_mul_of_nonneg_left (floor_power_bound a s hq hq'') hA).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Chart
end
