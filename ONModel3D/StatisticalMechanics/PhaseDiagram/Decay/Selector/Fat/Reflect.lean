module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Accumulate

/-! Reflection positivity for arbitrary finite linear combinations of fat marks.
The magnetic square uses disjoint supports and every mark has nonzero charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat

open Finset MeasureTheory Filter
open Mass (Space)
open scoped Classical ENNReal Topology

variable {α : ℝ} {H : ℕ → ℝ} {D b k g₀ g : ℕ} {U : Finset Cell} {Q : Square}
  {ι : Type} (T : Soup α H D b)

theorem Soup.positive_sum (hQ : T.fair Q) (S : Finset ι) (c : ι → ℝ) (w : ι → Word)
    (hw : ∀ i ∈ S, Apart (w i).place ∧ ∀ v, (w i).place v ∈ half D b g ∧ (w i).charge v ≠ 0) :
    (∑ i ∈ S, c i * meet α T.mass g Q (w i)) ^ 2 ≤
      Q.norm * ∑ i ∈ S, ∑ j ∈ S, c i * c j * mirrored T.mass g (w i) (w j) := by
  let e := (Fintype.equivFin S).symm
  have h1 (f : ι → ℝ) : ∑ i ∈ S, f i = ∑ i, f (e i) := by
    rw [sum_subtype S (p := fun i => i ∈ S) (fun _ => Iff.rfl)]
    exact (e.sum_comp fun v => f v).symm
  simp_rw [h1]
  exact T.positive g Q hQ _ (fun i => c (e i)) (fun i => w (e i)) fun i => hw _ (e i).2

/-- The choices of cells for all the marks in a tag, including the root. -/
def Tag.places (w : Tag k) (t : Run) (P : Finset Cell) : Finset (Σ _ : Cell, w.Mark → Cell) :=
  P.sigma fun x => (spots t.g (fun v => t.level k (w.scale v)) w.root x).filter Apart

def Tag.weight (w : Tag k) (α : ℝ) (t : Run) : ℝ :=
  ∏ v ∈ univ.erase w.root, pace α (t.level k) w.scale v

theorem gather_eq (t : Run) (w : Tag k) (Q : Square) : gather T g₀ U w Q t =
    ∑ p ∈ w.places t (t.cells k g₀ U), w.weight α t * meet α T.mass t.g Q (word t.g p.2) := by
  rw [gather, Tag.places, sum_sigma]
  exact sum_congr rfl fun x _ => (sum_filter _ _).symm

theorem pair_eq (t : Run) (w w' : Tag k) : pair T g₀ U w w' t =
    ∑ p ∈ w.places t (t.cells k g₀ U), ∑ p' ∈ w'.places t (t.cells k g₀ U),
      (w.weight α t * w'.weight α t) * mirrored T.mass t.g (word t.g p.2) (word t.g p'.2) := by
  rw [pair, Tag.places, Tag.places, sum_sigma]
  refine sum_congr rfl fun x _ => ?_
  simp only [sum_sigma]
  rw [sum_comm (s := filter _ _)]
  refine sum_congr rfl fun x' _ => ?_
  rw [twin, sum_filter]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : Apart z
  · simp only [hz, true_and, ite_true, sum_filter]; rfl
  · simp [hz]

/-- The reflection inequality before taking the mesh limit. -/
theorem positive_tags (hQ : T.fair Q) (hb : b ≤ g₀) (hU : U ⊆ half D b g₀) (S : Finset ι)
    (c : ι → ℝ) (w : ι → Tag k) (t : Run) (ht : g₀ ≤ t.a) (hg : g₀ ≤ t.g) :
    (∑ i ∈ S, c i * gather T g₀ U (w i) Q t) ^ 2 ≤
      Q.norm * ∑ i ∈ S, ∑ j ∈ S, c i * c j * pair T g₀ U (w i) (w j) t := by
  let P := t.cells k g₀ U
  let I := Σ i : ι, Σ _ : Cell, (w i).Mark → Cell
  let E : Finset I := S.sigma fun i => (w i).places t P
  have h1 := T.positive_sum (g := t.g) hQ E (fun p => c p.1 * (w p.1).weight α t)
    (fun p => word t.g p.2.2) (by
      rintro ⟨i, x, z⟩ hp
      obtain ⟨hx, hz⟩ := mem_sigma.mp (mem_sigma.mp hp).2
      obtain ⟨hs, ha⟩ := mem_filter.mp hz
      exact ⟨ha, fun v => ⟨tube_half hb hg ht hU (t.cells_sub _ _ _ hx) (tube_mono
        (t.interval ((w i).scale v)).1 (spots_tube hs v)), colour_ne_zero _ _ _⟩⟩)
  have h2 : (∑ i ∈ S, c i * gather T g₀ U (w i) Q t) =
      ∑ p ∈ E, c p.1 * (w p.1).weight α t * meet α T.mass t.g Q (word t.g p.2.2) := by
    unfold E
    rw [sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    rw [gather_eq, mul_sum]
    exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
  rw [h2]
  refine h1.trans_eq (congrArg (Q.norm * ·) ?_)
  unfold E
  rw [sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, sum_sigma]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm, pair_eq, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun p' _ => by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat
end
