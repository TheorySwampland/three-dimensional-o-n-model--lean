module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Window.Kept

/-! The permutation estimate on windows in cells which do not touch. The constants in
`PointBound` carry over with a loss of two per mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration

open Filter MeasureTheory
open Selector
open Selector.Circle
open scoped Classical Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

open Finset

variable {D g n R L : ℕ} {m : Fin N} {z : Fin n → Fat.Cell} {σ : Equiv.Perm (Fin n)}

/-- The lattice sum of the upper limits on the tori. -/
theorem density_sum (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hm : m ≠ i) (hjm : j ≠ m)
    (hF : Chain.IsFree i j ν) (hL : Low i j ν) {H : ℕ → ℝ}
    (hH : PointBound h i j (6 * D + 1) H) (hz : Fat.Apart z) (hD : ∀ v, z v ∈ Fat.cube D g)
    (hσ : ∀ v, σ v ≠ v) (hL' : 1 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∑ x ∈ tables L R (Fin n), (1 / (R : ℝ) ^ 3) ^ n *
        (bumps R g z x * density h i j R x σ) ≤
      H n * 2 ^ n * (∏ v, Fat.side g ^ 3 * Fat.near g (z v) (z (σ v))) + ε := by
  obtain ⟨κ, hk, hs⟩ := density_slice h hij hm hjm hF L n hL' (half_pos hε)
  have ha : 0 < min κ 1 := lt_min hk one_pos
  have ht := kept_sum h hij hm hjm (hF.bounded h hij) hL hH hz hD hσ ha (min_le_right _ _) L
    (half_pos hε)
  filter_upwards [hs, ht] with R hs ht
  have h1 := hs σ hσ
  let T := tables L R (Fin n)
  have hsub : T.filter (Crowded (min κ 1) R) ⊆ T.filter (Crowded κ R) := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1, crowded_mono (min_le_left _ _) (mem_filter.mp hx).2⟩
  have h2 : ∑ x ∈ T with Crowded (min κ 1) R x, (1 / (R : ℝ) ^ 3) ^ n *
      (bumps R g z x * density h i j R x σ) ≤ ε / 2 := by
    refine le_trans ?_ h1
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun x _ _ =>
      mul_nonneg (by positivity) (density_nonneg h hij _ _ _))
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
      (density_nonneg h hij R x σ) (bumps_le_one _ _ _ _)) (by positivity)
  rw [← sum_filter_add_sum_filter_not T (Crowded (min κ 1) R)]
  exact (add_le_add h2 ht).trans_eq (by ring)

/-- A finite sum of the torus masses, indexed by the marks in their chosen order. -/
def orderedMass (h : Threshold.BoundaryState β ν) (i j : Fin N) (L R k g : ℕ)
    (z : Fin n → Fat.Cell) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ x ∈ tables L R (Fin n), ((1 / (R : ℝ) ^ 3) ^ n * bumps R g z x) *
    (Circle.load h i j k x σ / double i j ν R ^ n)

theorem orderedMass_le (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hm : m ≠ i) (hjm : j ≠ m)
    (hF : Chain.IsFree i j ν) (hL : Low i j ν) {H : ℕ → ℝ}
    (hH : PointBound h i j (6 * D + 1) H) (hz : Fat.Apart z) (hD : ∀ v, z v ∈ Fat.cube D g)
    (hσ : ∀ v, σ v ≠ v) (hL' : 1 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ᶠ k in atTop, orderedMass h i j L R k g z σ ≤
      H n * 2 ^ n * (∏ v, Fat.side g ^ 3 * Fat.near g (z v) (z (σ v))) + ε := by
  filter_upwards [density_sum h hij hm hjm hF hL hH hz hD hσ hL' (half_pos hε),
    eventually_ge_atTop 1] with R hR hR1
  have hw (x) (_ : x ∈ tables L R (Fin n)) :
      0 ≤ (1 / (R : ℝ) ^ 3) ^ n * bumps R g z x ∧ (1 / (R : ℝ) ^ 3) ^ n * bumps R g z x ≤ 1 := by
    refine ⟨mul_nonneg (by positivity) (bumps_nonneg _ _ _ _), ?_⟩
    refine (mul_le_of_le_one_right (by positivity) (bumps_le_one _ _ _ _)).trans ?_
    rw [one_div]
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀
      (one_le_pow₀ (by exact_mod_cast hR1)))
  filter_upwards [sum_load_le h hij R σ _ hw (half_pos hε)] with k hk
  refine hk.trans ?_
  simp only [mul_assoc] at hR ⊢
  exact (add_le_add hR le_rfl).trans_eq (by ring)

variable {V : Type} [Fintype V]

theorem cellMass_eq (h : Threshold.BoundaryState β ν) (i j : Fin N) (D R k g : ℕ)
    (e : V ≃ Fin (Fintype.card V)) (z : V → Fat.Cell) (σ : Equiv.Perm V) :
    cellMass h i j D R k g V e z σ =
      orderedMass h i j (4 * D + 1) R k g (z ∘ e.symm) (e.permCongr σ) := by
  rw [orderedMass, ← sum_relabel _ _ e, cellMass]
  refine sum_congr rfl fun x _ => ?_
  refine congrArg (· * _) ?_
  have hp : bumps R g (z ∘ e.symm) (x ∘ e.symm) =
      ∏ v, Fat.bump g (z v) (Tensor.point R (x v)) :=
    Fintype.prod_equiv e.symm _ _ fun _ => rfl
  rw [hp, prod_div_distrib, prod_const, card_univ]
  ring

/-- The finite-volume version of `Fat.Soup.bound`, with volume sent to infinity first. -/
def CellBound (h : Threshold.BoundaryState β ν) (i j : Fin N) (D : ℕ) (H : ℕ → ℝ) : Prop :=
  ∀ g (V : Type) [Fintype V] (e : V ≃ Fin (Fintype.card V)) (z : V → Fat.Cell)
    (σ : Equiv.Perm V), Fat.Apart z → (∀ v, z v ∈ Fat.cube D g) → (∀ v, σ v ≠ v) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, ∀ᶠ k in atTop, cellMass h i j D R k g V e z σ ≤
      H (Fintype.card V) * (∏ v, Fat.side g ^ 3 * Fat.near g (z v) (z (σ v))) + ε

theorem cell_bound_of_point (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hm : m ≠ i)
    (hjm : j ≠ m) (hF : Chain.IsFree i j ν) (hL : Low i j ν) {H : ℕ → ℝ}
    (hH : PointBound h i j (6 * D + 1) H) : CellBound h i j D (fun n => H n * 2 ^ n) := by
  intro g V _ e z σ hz hD hσ ε hε
  have h1 : Fat.Apart (z ∘ e.symm) := fun k l hkl => hz _ _ (e.symm.injective.ne hkl)
  have h2 : (∏ w, Fat.side g ^ 3 * Fat.near g (z (e.symm w)) (z (e.symm (e.permCongr σ w)))) =
      ∏ v, Fat.side g ^ 3 * Fat.near g (z v) (z (σ v)) := by
    exact Fintype.prod_equiv e.symm _ _ fun w => by rw [Equiv.permCongr_apply, e.symm_apply_apply]
  have ht := orderedMass_le h hij hm hjm hF hL hH h1 (fun _ => hD _)
    (permCongr_ne e hσ) (by omega : 1 ≤ 4 * D + 1) hε
  simp only [Function.comp_apply, h2] at ht
  simpa only [cellMass_eq] using ht

/-- The estimate without tracking the dependence of the constant on the number of marks. -/
theorem cell_bound (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hm : m ≠ i)
    (hjm : j ≠ m) (hF : Chain.IsFree i j ν) (hL : Low i j ν) (hP : Chain.Pinch i j ν)
    (hα : Chain.Positive i j ν) (D : ℕ) :
    ∃ H : ℕ → ℝ, (∀ n, 0 < H n) ∧ CellBound h i j D H := by
  obtain ⟨H, hH⟩ := point_bound h hij hm hjm hL hP hα
    (L := 6 * D + 1) (by linarith [Nat.cast_nonneg (α := ℝ) D])
  exact ⟨_, fun n => mul_pos (hH n).1 (by positivity), cell_bound_of_point h hij hm hjm hF hL hH⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration
end
