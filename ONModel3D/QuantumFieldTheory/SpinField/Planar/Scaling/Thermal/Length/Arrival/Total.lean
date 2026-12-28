module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Extraction

/-! Disclose a chain only as far as its first entrance. Summing the
residual insertion over such prefixes recovers the original insertion
whenever all negative labels are inside the target set. Multiplicities
and all endpoint radii remain in the residual. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival

open MeasureTheory NonGaussian NonGaussian.Bridge
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (G : Graph I E)
  {q : I → ℝ} {a b : I} {A : I → Prop}

/-- The contribution of all strict prefixes, including the site where
the first entrance is made. The first holding time there is still free. -/
def enter (q : I → ℝ) (a : I) (A : I → Prop) (F : I → (I → ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' p : Entry A, arrival G q a p.val.2 p.val.1 (fun t => F p.val.2 (t 0))

theorem enter_mono (hq : 0 ≤ q) {F H : I → (I → ℝ) → ℝ≥0∞}
    (h : ∀ j, A j → ∀ r, 0 ≤ r → r ≤ q → (∀ i, A i → r i = q i) → F j r ≤ H j r) :
    enter G q a A F ≤ enter G q a A H := by
  refine tsum_le_tsum fun p => arrival_mono G hq fun t ht hu he => ?_
  exact h p.val.2 p.property.1 _ ht hu fun i hi => he i fun hm => p.property.2.1 i hm hi

theorem enter_congr (hq : 0 ≤ q) {F H : I → (I → ℝ) → ℝ≥0∞}
    (h : ∀ j r, 0 ≤ r → F j r = H j r) : enter G q a A F = enter G q a A H :=
  le_antisymm (enter_mono G hq fun j _ r hr _ _ => (h j r hr).le)
    (enter_mono G hq fun j _ r hr _ _ => (h j r hr).ge)

theorem enter_sum {α : Type} (S : Finset α) {F : α → I → (I → ℝ) → ℝ≥0∞}
    (h : ∀ x j, Measurable (F x j)) :
    enter G q a A (fun j r => ∑ x ∈ S, F x j r) =
      ∑ x ∈ S, enter G q a A (F x) := by
  unfold enter
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  exact tsum_congr fun p => arrival_sum G S q a p.val.2 p.val.1
    (F := fun x t => F x p.val.2 (t 0)) (fun x => (h x _).comp (measurable_pi_apply 0))

theorem enter_mul (c : ℝ≥0∞) {F : I → (I → ℝ) → ℝ≥0∞}
    (h : ∀ j, Measurable (F j)) :
    enter G q a A (fun j r => c * F j r) = c * enter G q a A F := by
  unfold enter
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun p =>
    arrival_const_mul G _ _ _ _ _ ((h _).comp (measurable_pi_apply 0))

private theorem tagged_total (hq : 0 ≤ q) (p n : I → ℕ) :
    ENNReal.ofReal (Sector.residual G q (p + Pi.single a 1) n) =
      ∑ b, Marked.total G q a b (fun r => ENNReal.ofReal (Sector.terminal G r p n b)) := by
  rw [Sector.residual, ENNReal.ofReal_div_of_pos (vacuum_pos G q),
    ← Chain.read_tagged G hq a p n, ENNReal.div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Marked.total, Marked.read_sum _ _ _ _ (Sector.continuous_terminal G p n b).measurable.ennreal_ofReal,
    ENNReal.div_eq_inv_mul]
  simp only [Marked.cost, ENNReal.ofReal_mul (vacuum_pos _ _).le]

private theorem marked_first {f : (I → ℝ) → ℝ≥0∞} (hf : Measurable f)
    (ha : A b ∨ f = 0) :
    Marked.total G q a b f = enter G q a A (fun j r => Marked.total G r j b f) := by
  have hs (w : List I) (hw : Marked.read G q a b f w ≠ 0) :
      Height.First A (fun _ => True) w := by
    rcases ha with hb | rfl
    · cases w with
      | nil => exact (hw rfl).elim
      | cons x w =>
        have he : x = a ∧ finish x w = b := by
          by_contra hn
          exact hw (by rw [Marked.read,ite_eq_right hn])
        exact Height.first_of_forall (finish_mem x w) (he.2.symm ▸ hb) (by simp)
    · have hz : Marked.endCost G b 0 = 0 := by
        funext t
        simp [Marked.endCost,Marked.cost,hold]
      cases w <;> simp [Marked.read,hz] at hw
      exact (hw.2.2 (run_zero _ _ _ _)).elim
  rw [Marked.total,Cut.supported _ hs]
  exact tsum_congr fun p => Marked.suffix G q a b hf p.val.1 p.val.2

/-- First-entrance identity for a distinguished positive label and any
remaining positive and negative labels. -/
theorem rejoin (hq : 0 ≤ q) (p n : I → ℕ) (hn : ∀ i, n i ≠ 0 → A i) :
    enter G q a A (fun j r => ENNReal.ofReal (Sector.residual G r (p + Pi.single j 1) n)) =
      ENNReal.ofReal (Sector.residual G q (p + Pi.single a 1) n) := by
  let F (b : I) (r : I → ℝ) := ENNReal.ofReal (Sector.terminal G r p n b)
  have hf (b : I) : Measurable (F b) :=
    (Sector.continuous_terminal G p n b).measurable.ennreal_ofReal
  have ht (b j : I) : Measurable (fun r => Marked.total G r j b (F b)) :=
    Measurable.tsum fun w => Marked.measurable_read G j b (hf b) w
  rw [tagged_total G hq p n]
  refine (enter_congr G hq (H := fun j r => ∑ b, Marked.total G r j b (F b))
    (fun _ _ hr => tagged_total G hr p n)).trans ?_
  rw [enter_sum G Finset.univ (F := fun b j r => Marked.total G r j b (F b)) ht]
  refine Finset.sum_congr rfl fun b _ => (marked_first G (hf b) ?_).symm
  by_cases hb : n b = 0
  · exact .inr (funext fun r => by simp [F,Sector.terminal,hb])
  · exact .inl (hn b hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival
