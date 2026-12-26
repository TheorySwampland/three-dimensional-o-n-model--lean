module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Scan.Past

/-! A fixed initial part of the schedule, possibly ending at a completed round. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Scan

open Moderate MeasureTheory
open QuantumFieldTheory.SpinField.Critical.Charge (spinProj)

variable {N : ℕ+} {a b : Fin N} {T : Type} [Fintype T] [DecidableEq T] {R : ℕ}
  (hab : a ≠ b) (H : (Vertex T → Spin N) → ℝ) (P : Plan T R) (ω : Tape T R)
  (σ : Vertex T → Spin N)

open Classical in
def collected (D : Set (Slot T R)) : Finset (Vertex T) :=
  Finset.univ.filter fun v => ∃ j ∈ D, v = .inr (P.site j) ∧ picked hab H P ω σ j

open Classical in
theorem mem_collected (D : Set (Slot T R)) (v : Vertex T) :
    v ∈ collected hab H P ω σ D ↔
      ∃ j ∈ D, v = .inr (P.site j) ∧ picked hab H P ω σ j :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

theorem collected_mono {D E : Set (Slot T R)} (h : D ⊆ E) :
    collected hab H P ω σ D ⊆ collected hab H P ω σ E := by
  intro v hv
  obtain ⟨j,hj,he⟩ := (mem_collected hab H P ω σ D v).mp hv
  exact (mem_collected hab H P ω σ E v).mpr ⟨j,h hj,he⟩

theorem collected_congr (τ : Vertex T → Spin N) {D : Set (Slot T R)}
    (h : ∀ j ∈ D, picked hab H P ω τ j ↔ picked hab H P ω σ j) :
    collected hab H P ω τ D = collected hab H P ω σ D := by
  ext v
  rw [mem_collected, mem_collected]
  exact exists_congr fun j => and_congr_right fun hj => and_congr_right fun _ => h j hj

theorem read_eq (i : Slot T R) :
    read hab H P ω σ i = collected hab H P ω σ (Set.Iio i) := by
  ext v
  rw [mem_read, mem_collected]
  rfl

theorem adapted_collected {D : Set (Slot T R)} (hD : IsLowerSet D) :
    Adapted a b fun σ => collected hab H P ω σ D := by
  intro σ τ h
  refine collected_congr hab H P ω σ τ ?_
  intro j hj
  refine and_congr_left' (earlier hab H P ω σ ω τ j (fun _ _ => rfl) ?_).2.2
  intro v hv
  rw [read_eq] at hv
  exact h v (collected_mono hab H P ω σ (fun _ hk => hD (le_of_lt hk) hj) hv)

theorem levels_collected {D : Set (Slot T R)}
    (hD : ∀ j ∈ D, MeasurableSet {σ | accept hab H P ω σ j}) :
    Record.Levels fun σ => collected hab H P ω σ D := by
  intro S
  have he : {σ | collected hab H P ω σ D = S} =
      ⋂ v, {σ | v ∈ collected hab H P ω σ D ↔ v ∈ S} := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff]
  rw [he]
  refine .iInter fun v => MeasurableSet.iff ?_ (.const _)
  have hm : {σ | v ∈ collected hab H P ω σ D} =
      ⋃ j ∈ D, {σ | v = .inr (P.site j)} ∩
        ({σ | accept hab H P ω σ j} ∩ {σ | P.bit ω j = true}) := by
    ext σ
    simp only [Set.mem_ofPred_eq, mem_collected, picked, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
  rw [hm]
  exact .iUnion fun j => .iUnion fun hj => (MeasurableSet.const _).inter ((hD j hj).inter (.const _))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Scan
end
