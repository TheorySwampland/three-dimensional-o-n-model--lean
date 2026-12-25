module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Cross
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Twin

/-! Fat labels on a region. The pairing with a magnetic square converges to the
corresponding chain pairing, and two reflected labels count just the circles through all marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat

open Finset MeasureTheory Filter
open Mass (Space)
open scoped Classical ENNReal Topology

/-- One distinguished mark and an assignment of the other marks to the scales. -/
structure Tag (k : ℕ) where
  Mark : Type
  [fintype : Fintype Mark]
  scale : Mark → Fin k
  root : Mark

attribute [instance] Tag.fintype

variable {α : ℝ} {H : ℕ → ℝ} {D b k g₀ : ℕ} {U : Finset Cell} {Q : Square}

/-- The number of orders for the tag. -/
def Tag.score (w : Tag k) : ℝ := Mass.sided w.scale (univ.erase w.root)

variable (T : Soup α H D b)

/-- The pairing with a magnetic square. -/
def gather (g₀ : ℕ) (U : Finset Cell) (w : Tag k) (Q : Square) (t : Run) : ℝ :=
  ∑ x ∈ t.cells k g₀ U, fan T t.g (t.level k) w.scale w.root x Q

/-- The reflected pairing of two tags. -/
def pair (g₀ : ℕ) (U : Finset Cell) (w w' : Tag k) (t : Run) : ℝ :=
  ∑ x ∈ t.cells k g₀ U, ∑ x' ∈ t.cells k g₀ U,
    twin T t.g (t.level k) w.scale w.root w'.scale w'.root x x'

/-- The circles through all marks of the tags. -/
def shared (g₀ : ℕ) (U : Finset Cell) (w w' : Tag k) (t : Run) : ℝ :=
  ∑ x ∈ t.cells k g₀ U, ∑ x' ∈ t.cells k g₀ U,
    loops T t.g (t.level k) w.scale w.root w'.scale w'.root x x'

theorem tendsto_gather (hQ : T.fair Q) (hb : b ≤ g₀) (hU : U ⊆ half D b g₀) (w : Tag k) :
    Tendsto (gather T g₀ U w Q) refineLimit (𝓝 (w.score * (3 * α * (shine g₀ U Q).toReal))) := by
  obtain ⟨_, _, _, M, hM⟩ := T.potential _ hQ
  have hM0 : 0 ≤ max 0 M := le_max_left _ _
  have hM' (i y) : Q.first i y ≤ max 0 M ∧ Q.second i y ≤ max 0 M :=
    ⟨(hM i y).1.trans (le_max_right _ _), (hM i y).2.trans (le_max_right _ _)⟩
  let C := misses α H Q (max 0 M) w.Mark
  let A (t : Run) := 3 * α * ∑ x ∈ t.cells k g₀ U, (bundle t.g (t.level k) w.scale w.root x Q).toReal
  have h1 : Tendsto A refineLimit (𝓝 (w.score * (3 * α * (shine g₀ U Q).toReal))) := by
    rw [mul_left_comm]
    exact (tendsto_bundle w.scale w.root hQ hU).const_mul _
  have h2 : Tendsto (fun t => gather T g₀ U w Q t - A t) refineLimit (𝓝 0) := by
    have h3 := (tendsto_loss k).const_mul (size g₀ U * |C|)
    rw [mul_zero] at h3
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [tendsto_first.eventually (eventually_ge_atTop g₀),
      tendsto_first.eventually (eventually_ge_atTop 1), fine k,
      tendsto_mesh.eventually (eventually_ge_atTop g₀)] with t ht ha hf hg
    have h4 := loss_nonneg (t.le_last k)
    dsimp only [A]
    rw [Real.norm_eq_abs, gather, mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h5 := sum_le_sum (s := t.cells k g₀ U) fun x hx =>
      fan_near (r := w.root) T hM0 hM' ha (fun v => t.interval (w.scale v)) (t.le_last k)
        (g := t.g) (by omega) (x₀ := x) fun z hz v =>
          (mem_filter.mp (tube_half hb hg ht hU (t.cells_sub _ _ _ hx)
            (tube_mono (t.interval (w.scale v)).1 (spots_tube hz v)))).1
    rw [sum_const, nsmul_eq_mul] at h5
    refine h5.trans ?_
    calc _ = size t.g (t.cells k g₀ U) * (C * loss t.a (t.last k)) := by rw [size, mul_assoc]
      _ ≤ size t.g (t.cells k g₀ U) * (|C| * loss t.a (t.last k)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self C) h4) (size_nonneg _ _)
      _ ≤ _ := by
        rw [mul_assoc (size g₀ U)]
        exact mul_le_mul_of_nonneg_right (size_cells hg k U) (by positivity)
  simpa only [zero_add, sub_add_cancel] using h2.add h1

theorem tendsto_pair (hb : b ≤ g₀) (hU : U ⊆ half D b g₀) (w w' : Tag k) :
    Tendsto (fun t => pair T g₀ U w w' t - 3 / 2 * shared T g₀ U w w' t) refineLimit (𝓝 0) := by
  let C := splits α H (2 ^ b) w.Mark w'.Mark
  have h1 := (tendsto_loss k).const_mul (size g₀ U ^ 2 * |C|)
  rw [mul_zero] at h1
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [tendsto_first.eventually (eventually_ge_atTop g₀),
    tendsto_first.eventually (eventually_ge_atTop 1), fine k,
    tendsto_mesh.eventually (eventually_ge_atTop g₀)] with t ht ha hf hg
  let P := t.cells k g₀ U
  have h2 (x) (hx : x ∈ P) : tube t.g t.a x ⊆ half D b t.g :=
    tube_half hb hg ht hU (t.cells_sub _ _ _ hx)
  have h3 (x) (hx : x ∈ P) (y) (hy : y ∈ tube t.g t.a (mirror x)) : mirror y ∈ half D b t.g :=
    h2 x hx (by simpa only [mirror_mirror] using mirror_tube hy)
  have h4 (x) (hx : x ∈ P) (x') (hx' : x' ∈ P) :=
    twin_near (r := w.root) (r' := w'.root) T ha (fun v => t.interval (w.scale v))
      (fun v => t.interval (w'.scale v)) (t.le_last k) (g := t.g) (by omega) (x := x) (x' := x')
      (K := 2 ^ b) (one_le_pow₀ one_le_two) (fun y hy y' hy' =>
        by simpa only [mirror_mirror] using near_half (hb.trans hg) (h2 x hx hy) (h3 x' hx' y' hy'))
      (fun y hy y' hy' =>
        by simpa only [mirror_mirror] using (gap_half (h2 x hx hy) (h3 x' hx' y' hy')).1)
      (fun _ hy => (mem_filter.mp (h2 x hx hy)).1) (fun y hy =>
        by simpa only [mirror_mirror] using mirror_cube (mem_filter.mp (h3 x' hx' y hy)).1)
  rw [Real.norm_eq_abs, pair, shared]
  simp only [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x hx =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum (h4 x hx))).trans ?_)
  rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have h5 := loss_nonneg (t.le_last k)
  change (P.card : ℝ) * (P.card * (side t.g ^ 6 * (C * loss t.a (t.last k)))) ≤ _
  calc _ = size t.g P ^ 2 * (C * loss t.a (t.last k)) := by rw [size]; ring
    _ ≤ size t.g P ^ 2 * (|C| * loss t.a (t.last k)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self C) h5) (sq_nonneg _)
    _ ≤ _ := by
      rw [mul_assoc (size g₀ U ^ 2)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (size_nonneg _ _) (size_cells hg k U) 2)
        (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat
end
