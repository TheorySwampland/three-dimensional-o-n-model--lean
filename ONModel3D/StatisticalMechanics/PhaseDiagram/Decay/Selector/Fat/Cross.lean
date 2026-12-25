module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Flat
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Fan

/-! Integration of all the paths through one label, including both exterior potentials.
This is the chain contribution to the second formula of lemma four of decay-vanish.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat

open Finset MeasureTheory Filter
open Mass (Space)
open scoped Classical ENNReal Topology

variable {V : Type} [Fintype V] {k g₀ D b : ℕ} {f f' : Space → ℝ} {U : Finset Cell}
  {α : ℝ} {H : ℕ → ℝ} {T : Soup α H D b} {Q : Square}

/-- The complete paths at all the cells away from the ends. -/
theorem tendsto_crossings (s : V → Fin k) (r : V)
    (hf : Continuous f) (hf' : Continuous f') (hp : ∀ y, 0 < f y) (hp' : ∀ y, 0 < f' y)
    {M : ℝ} (hM : ∀ y, f y ≤ M ∧ f' y ≤ M) (hU : U ⊆ half D b g₀) :
    let F := fun y => ENNReal.ofReal (f y)
    let F' := fun y => ENNReal.ofReal (f' y)
    Tendsto (fun t : Run => ∑ x ∈ t.cells k g₀ U, crossings t.g (t.level k) s r x F F')
      refineLimit (𝓝 (Mass.sided s (univ.erase r) * region g₀ U (fun y => F y * F' y))) := by
  intro F F'
  let G := fun y => F y * F' y
  let N := (Mass.sided s (univ.erase r) : ℝ≥0∞)
  have hN : N ≠ ∞ := ENNReal.natCast_ne_top _
  have hm : Measurable G := hf.measurable.ennreal_ofReal.mul hf'.measurable.ennreal_ofReal
  have hfin : ENNReal.ofReal M * ENNReal.ofReal M ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hB (y : Space) : G y ≤ ENNReal.ofReal M * ENNReal.ofReal M :=
    mul_le_mul' (ENNReal.ofReal_le_ofReal (hM y).1) (ENNReal.ofReal_le_ofReal (hM y).2)
  have hX : region g₀ U G ≠ ∞ := region_ne_top hfin fun _ _ y _ => hB y
  have hNX := ENNReal.mul_ne_top hN hX
  have h1 := ENNReal.Tendsto.const_mul (tendsto_fit k g₀ U hm hfin hB) (.inr hN)
  refine (ENNReal.tendsto_nhds hNX).mpr fun ε hε => ?_
  have h2 := ENNReal.half_pos hε.ne'
  obtain ⟨η, hη, hsmall⟩ := ENNReal.exists_nnreal_pos_mul_lt
    (ENNReal.add_ne_top.mpr ⟨hX, ENNReal.ofReal_ne_top (r := size g₀ U)⟩) h2.ne'
  filter_upwards [(ENNReal.tendsto_nhds hNX).mp h1 _ h2,
    eventually_crossings s r hf hf' hp hp' hM hU (ENNReal.coe_ne_zero.mpr hη.ne'),
    tendsto_mesh.eventually (eventually_ge_atTop g₀)] with t ht hl hg
  let P := t.cells k g₀ U
  let A := ∑ x ∈ P, crossings t.g (t.level k) s r x F F'
  have h3 : ∑ x ∈ P, passage t.g F F' [x] = fit t.g P G := rfl
  have h4 : fit t.g P G ≤ region g₀ U G :=
    (fit_mono (t.cells_sub k _ U)).trans (fit_le hg hm)
  have h5 : ∑ x ∈ P, volume (room t.g x) ≤ ENNReal.ofReal (size g₀ U) := by
    simp only [volume_room, sum_const, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (size_cells hg k U)
  have h6 : (η : ℝ≥0∞) * fit t.g P G + η * ∑ x ∈ P, volume (room t.g x) ≤ ε / 2 := by
    rw [← mul_add]
    exact (mul_le_mul_right (add_le_add h4 h5) _).trans hsmall.le
  have h7 : N * fit t.g P G ≤ A + ε / 2 := by
    have h8 := sum_le_sum (s := P) fun x hx => (hl x hx).2
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, h3, add_assoc] at h8
    exact h8.trans (add_le_add_right h6 _)
  have h8 : A ≤ N * fit t.g P G + ε / 2 := by
    have h9 := sum_le_sum (s := P) fun x hx => (hl x hx).1
    rw [← mul_sum, h3, add_mul] at h9
    exact h9.trans (add_le_add_right (le_self_add.trans h6) _)
  constructor
  · rw [tsub_le_iff_right]
    refine (tsub_le_iff_right.mp ht.1).trans ((add_le_add_left h7 _).trans_eq ?_)
    rw [add_assoc, ENNReal.add_halves]
  · refine h8.trans ((add_le_add_left ht.2 _).trans_eq ?_)
    rw [add_assoc, ENNReal.add_halves]

/-- The product of the two potentials of one term in the magnetic square. -/
def Square.ray (Q : Square) (i : Fin Q.card) (y : Space) : ℝ≥0∞ :=
  ENNReal.ofReal (Q.first i y) * ENNReal.ofReal (Q.second i y)

/-- The magnetic pairing on the region. -/
def shine (g₀ : ℕ) (U : Finset Cell) (Q : Square) : ℝ≥0∞ :=
  ∑ i, region g₀ U (Q.ray i)

theorem shine_ne_top (hQ : T.fair Q) (g₀ : ℕ) (U : Finset Cell) : shine g₀ U Q ≠ ∞ := by
  obtain ⟨_, _, _, M, hM⟩ := T.potential _ hQ
  refine ENNReal.sum_ne_top.mpr fun i _ => region_ne_top
    (M := ENNReal.ofReal M * ENNReal.ofReal M)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) fun _ _ y _ => ?_
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hM i y).1) (ENNReal.ofReal_le_ofReal (hM i y).2)

/-- Summing the chains and removing the cells gives the magnetic pairing times the
number of orders within the scales. -/
theorem tendsto_bundle (s : V → Fin k) (r : V) (hQ : T.fair Q) (hU : U ⊆ half D b g₀) :
    Tendsto (fun t : Run => ∑ x ∈ t.cells k g₀ U, (bundle t.g (t.level k) s r x Q).toReal)
      refineLimit (𝓝 ((Mass.sided s (univ.erase r) : ℝ) * (shine g₀ U Q).toReal)) := by
  obtain ⟨hc, hp, _, M, hM⟩ := T.potential _ hQ
  have h1 := tendsto_finsetSum univ fun i _ => tendsto_crossings s r (hc i).1 (hc i).2
    (fun y => (hp i y).1) (fun y => (hp i y).2) (hM i) hU
  have h2 : Tendsto (fun t : Run => ∑ x ∈ t.cells k g₀ U, bundle t.g (t.level k) s r x Q)
      refineLimit (𝓝 (Mass.sided s (univ.erase r) * shine g₀ U Q)) := by
    rw [shine, mul_sum]
    exact h1.congr fun t => sum_comm
  have h3 := ENNReal.mul_ne_top (ENNReal.natCast_ne_top (Mass.sided s (univ.erase r))) (shine_ne_top hQ g₀ U)
  have h4 := (ENNReal.tendsto_toReal h3).comp h2
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h4
  refine h4.congr' ?_
  filter_upwards [h2.eventually_lt_const (lt_top_iff_ne_top.mpr h3)] with t ht
  exact ENNReal.toReal_sum (ENNReal.sum_ne_top.mp ht.ne)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat
end
