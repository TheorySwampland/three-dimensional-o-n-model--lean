module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Project

/-! The touching cells can be put back on a single circle after the projection.
For fixed tube exponents the normalizing factors are constant as the mesh is refined. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat

open Finset MeasureTheory Filter
open Mass (Space)
open scoped Classical ENNReal Topology

variable {α : ℝ} {H : ℕ → ℝ} {D b k g g₀ : ℕ} {U : Finset Cell} {V W : Type}
  [Fintype V] [Fintype W] {r : V} {r' : W} {d : V → ℕ} {d' : W → ℕ}

/-- The two independent sets of positions of the marks, with both roots in the region. -/
def placesPair (g : ℕ) (P : Finset Cell) (d : V → ℕ) (r : V) (d' : W → ℕ) (r' : W) :
    Finset (Σ _ : Cell, Σ _ : Cell, Σ _ : (V → Cell), W → Cell) :=
  P.sigma fun x => P.sigma fun x' => (spots g d r x).sigma fun _ => spots g d' r' x'

def joinPair (z : Σ _ : Cell, Σ _ : Cell, Σ _ : (V → Cell), W → Cell) : V ⊕ W → Cell :=
  Sum.elim z.2.2.1 fun v => mirror (z.2.2.2 v)

theorem joinPair_inj (P : Finset Cell) :
    Set.InjOn (joinPair (V := V) (W := W)) ↑(placesPair g P d r d' r') := by
  rintro ⟨x, x', z, z'⟩ hp ⟨y, y', u, u'⟩ hq h
  have h1 : z = u := funext fun v => congrFun h (.inl v)
  have h2 : z' = u' := by
    funext v
    have h3 : mirror (z' v) = mirror (u' v) := congrFun h (.inr v)
    simpa only [mirror_mirror] using congrArg mirror h3
  subst u u'
  obtain ⟨hz, hz'⟩ := mem_sigma.mp (mem_sigma.mp (mem_sigma.mp hp).2).2
  obtain ⟨hu, hu'⟩ := mem_sigma.mp (mem_sigma.mp (mem_sigma.mp hq).2).2
  have h3 : x = y := (mem_spots.mp hz).1.symm.trans (mem_spots.mp hu).1
  have h4 : x' = y' := (mem_spots.mp hz').1.symm.trans (mem_spots.mp hu').1
  rw [h3, h4]

theorem sum_join (P : Finset Cell) (f : (V ⊕ W → Cell) → ℝ) :
    ∑ x ∈ P, ∑ x' ∈ P, ∑ z ∈ spots g d r x, ∑ z' ∈ spots g d' r' x',
      f (Sum.elim z fun v => mirror (z' v)) = ∑ p ∈ placesPair g P d r d' r', f (joinPair p) := by
  simp only [placesPair, sum_sigma, joinPair]

variable (T : Soup α H D b)

/-- All circles through the two sets of marks, with touching cells allowed. -/
def complete (g₀ : ℕ) (U : Finset Cell) (w w' : Tag k) (t : Run) : ℝ :=
  ∑ x ∈ t.cells k g₀ U, ∑ x' ∈ t.cells k g₀ U,
    ∑ z ∈ spots t.g (fun v => t.level k (w.scale v)) w.root x,
    ∑ z' ∈ spots t.g (fun v => t.level k (w'.scale v)) w'.root x',
      paces α (t.level k) w.scale w.root w'.scale w'.root *
        circle (T.mass t.g (w.Mark ⊕ w'.Mark)) (Sum.elim z fun v => mirror (z' v))

theorem circle_nonneg (g : ℕ) (z : V → Cell) : 0 ≤ circle (T.mass g V) z :=
  sum_nonneg fun σ _ => T.nonneg _ _ _ σ

/-- The total contribution of touching cells in a cube. -/
def crowd (V : Type) [Fintype V] (g : ℕ) : ℝ :=
  ∑ z ∈ (Fintype.piFinset fun _ : V => cube D g) with ¬ Apart z, circle (T.mass g V) z

theorem le_crowd {A : Finset (V → Cell)}
    (h : ∀ z ∈ A, (∀ v, z v ∈ cube D g) ∧ ¬ Apart z) :
    ∑ z ∈ A, circle (T.mass g V) z ≤ crowd T V g :=
  sum_le_sum_of_subset_of_nonneg (fun z hz => mem_filter.mpr
    ⟨Fintype.mem_piFinset.mpr (h z hz).1, (h z hz).2⟩) fun _ _ _ => circle_nonneg T _ _

theorem crowd_le (P : Finset Cell)
    (hP : ∀ x ∈ P, ∀ z ∈ spots g d r x, ∀ v, z v ∈ cube D g)
    (hP' : ∀ x ∈ P, ∀ z ∈ spots g d' r' x, ∀ v, z v ∈ cube D g) :
    ∑ x ∈ P, ∑ x' ∈ P, ∑ z ∈ spots g d r x, ∑ z' ∈ spots g d' r' x',
      (if Apart z ∧ Apart z' then 0 else
        circle (T.mass g (V ⊕ W)) (Sum.elim z fun v => mirror (z' v))) ≤ crowd T (V ⊕ W) g := by
  let F (z : V ⊕ W → Cell) := circle (T.mass g (V ⊕ W)) z
  calc
    _ ≤ ∑ x ∈ P, ∑ x' ∈ P, ∑ z ∈ spots g d r x, ∑ z' ∈ spots g d' r' x',
        (if ¬ Apart (Sum.elim z fun v => mirror (z' v)) then F (Sum.elim z fun v => mirror (z' v))
          else 0) := by
      refine sum_le_sum fun x _ => sum_le_sum fun x' _ => sum_le_sum fun z _ =>
        sum_le_sum fun z' _ => ?_
      by_cases ha : Apart (Sum.elim z fun v => mirror (z' v))
      · have h1 : Apart z := fun v u h => ha (.inl v) (.inl u) (by simpa using h)
        have h2 : Apart z' := apart_mirror.mp fun v u h => ha (.inr v) (.inr u) (by simpa using h)
        rw [ite_eq_left ⟨h1, h2⟩, ite_eq_right (not_not.mpr ha)]
      · rw [ite_eq_left ha]
        split_ifs
        · exact circle_nonneg T _ _
        · exact le_rfl
    _ ≤ _ := by
      rw [sum_join (f := fun z => if ¬ Apart z then F z else 0), ← sum_filter]
      rw [← sum_image ((joinPair_inj P).mono (filter_subset _ _))]
      refine le_crowd T fun z hz => ?_
      obtain ⟨⟨x, x', z, z'⟩, h, rfl⟩ := mem_image.mp hz
      obtain ⟨hp, ha⟩ := mem_filter.mp h
      obtain ⟨hx, h1⟩ := mem_sigma.mp hp
      obtain ⟨hx', h2⟩ := mem_sigma.mp h1
      obtain ⟨hz, hz'⟩ := mem_sigma.mp h2
      refine ⟨?_, ha⟩
      rintro (v | v)
      exacts [hP x hx z hz v, mirror_cube (hP' x' hx' z' hz' v)]

theorem complete_sub_bound (P : Finset Cell) (w w' : Tag k) (t : Run)
    (hP : ∀ x ∈ P, ∀ z ∈ spots t.g (fun v => t.level k (w.scale v)) w.root x,
      ∀ v, z v ∈ cube D t.g)
    (hP' : ∀ x ∈ P, ∀ z ∈ spots t.g (fun v => t.level k (w'.scale v)) w'.root x,
      ∀ v, z v ∈ cube D t.g) (he : P = t.cells k g₀ U) :
    |complete T g₀ U w w' t - shared T g₀ U w w' t| ≤
      |paces α (t.level k) w.scale w.root w'.scale w'.root| * crowd T (w.Mark ⊕ w'.Mark) t.g := by
  let c := paces α (t.level k) w.scale w.root w'.scale w'.root
  have h1 := mul_le_mul_of_nonneg_left (crowd_le T P hP hP') (abs_nonneg c)
  refine le_trans ?_ h1
  rw [he]
  simp only [complete, shared, loops, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun x' _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z' _ => ?_))))
  split_ifs
  · rw [sub_self, abs_zero, mul_zero]
  · rw [sub_zero, abs_mul, abs_of_nonneg (circle_nonneg T _ _)]

theorem tendsto_complete (hb : b ≤ g₀) (hU : U ⊆ half D b g₀) (w w' : Tag k) :
    Tendsto (fun t => complete T g₀ U w w' t - shared T g₀ U w w' t) refineLimit (𝓝 0) := by
  have h1 : Tendsto (fun t : Run => |paces α (t.level k) w.scale w.root w'.scale w'.root| *
      crowd T (w.Mark ⊕ w'.Mark) t.g) refineLimit (𝓝 0) := by
    intro s hs
    refine eventually_refine.mpr (.of_forall fun h => .of_forall fun a => ?_)
    have h2 := (T.crowd (w.Mark ⊕ w'.Mark)).const_mul
      |paces α (Run.level (h, a, 0) k) w.scale w.root w'.scale w'.root|
    rw [mul_zero] at h2
    exact h2 hs
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [tendsto_first.eventually (eventually_ge_atTop g₀),
    tendsto_mesh.eventually (eventually_ge_atTop g₀)] with t ht hg
  rw [Real.norm_eq_abs]
  exact complete_sub_bound T _ w w' t (fun x hx z hz v =>
    (mem_filter.mp (tube_half hb hg ht hU (t.cells_sub _ _ _ hx)
      (tube_mono (t.interval (w.scale v)).1 (spots_tube hz v)))).1)
    (fun x hx z hz v => (mem_filter.mp (tube_half hb hg ht hU (t.cells_sub _ _ _ hx)
      (tube_mono (t.interval (w'.scale v)).1 (spots_tube hz v)))).1) rfl

/-- A test on the circles can be read without any separation conditions. -/
theorem score_le_complete {ι : Type} (hb : b ≤ g₀) (hU : U ⊆ half D b g₀)
    (hX : 0 < (core_square g₀ U).toReal) (S : Finset ι) (c : ι → ℝ) (w : ι → Tag k)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t in refineLimit,
      α ^ 2 * score S c w ^ 2 * (core_square g₀ U).toReal ≤
        (∑ i ∈ S, ∑ j ∈ S, c i * c j * complete T g₀ U (w i) (w j) t) + ε := by
  have h1 := tendsto_finsetSum S fun i _ => tendsto_finsetSum S fun j _ =>
    (tendsto_complete T hb hU (w i) (w j)).const_mul (c i * c j)
  simp only [mul_zero, sum_const_zero, mul_sub, sum_sub_distrib] at h1
  filter_upwards [score_le T hb hU hX S c w (half_pos hε),
    h1.eventually (le_mem_nhds (neg_neg_of_pos (half_pos hε)))] with t ht ht'
  unfold form at ht
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat
end
