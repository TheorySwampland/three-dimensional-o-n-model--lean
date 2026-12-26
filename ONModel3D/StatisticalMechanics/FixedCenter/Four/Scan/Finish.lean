module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Scan.Interval

/-! The information gained through any fixed round as the sum of individual increments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Scan

open Moderate MeasureTheory
open QuantumFieldTheory.SpinField.Critical.Charge (spinProj)

variable {N : ℕ+} {a b : Fin N} {T : Type} [Fintype T] [DecidableEq T] {R : ℕ}
  (hab : a ≠ b) (H : (Vertex T → Spin N) → ℝ) (P : Plan T R) (ω : Tape T R)


def Plan.slots (P : Plan T R) : (Fin R × T) ≃ Slot T R where
  toFun y := P.atSite y.1 y.2
  invFun i := (stage i, P.site i)
  left_inv _ := Prod.ext rfl (Plan.site_atSite ..)
  right_inv _ := Plan.atSite_site ..

omit [DecidableEq T] in
theorem sum_slots (P : Plan T R) (g : Slot T R → ℝ) :
    ∑ i, g i = ∑ j, ∑ x, g (P.atSite j x) := by
  rw [← Equiv.sum_comp P.slots g, Fintype.sum_prod_type]
  rfl

def finish (j : Fin R) (σ : Vertex T → Spin N) :=
  collected hab H P ω σ {i | stage i ≤ j}

omit [DecidableEq T] in
theorem lower_stage (j : Fin R) : IsLowerSet {i : Slot T R | stage i ≤ j} := by
  intro i k h hi
  rcases h.lt_or_eq with h' | rfl
  · exact (stage_le h').trans hi
  · exact hi

theorem adapted_finish (j : Fin R) : Adapted a b (finish hab H P ω j) :=
  adapted_collected hab H P ω (lower_stage j)

theorem levels_finish (j : Fin R) (hH : Continuous H) :
    Record.Levels (finish hab H P ω j) :=
  levels_collected hab H P ω fun i _ => measurableSet_accept hab H P ω i hH

theorem post_subset_finish (i : Slot T R) (j : Fin R) (σ : Vertex T → Spin N) (h : stage i ≤ j) :
    post hab H P ω i σ ⊆ finish hab H P ω j σ :=
  collected_mono hab H P ω σ fun _ hk => lower_stage j (Set.mem_Iic.mp hk) h

theorem telescope (r : Fin R) (σ : Vertex T → Spin N) (Φ : Finset (Vertex T) → ℝ) :
    Φ (finish hab H P ω r σ) - Φ ∅ = ∑ j ∈ Finset.Iic r, ∑ x : T,
      (Φ (post hab H P ω (P.atSite j x) σ) - Φ (pre hab H P ω (P.atSite j x) σ)) := by
  let D := Finset.univ.filter fun i : Slot T R => stage i ≤ r
  have hd : (D : Set (Slot T R)) = {i | stage i ≤ r} := by ext; simp [D]
  have hh := telescope_initial hab H P ω σ D (hd.symm ▸ lower_stage r) Φ
  rw [hd,show D = Finset.univ.filter (fun i : Slot T R => stage i ≤ r) from rfl,
    Finset.sum_filter, sum_slots P] at hh
  have he : Finset.Iic r = Finset.univ.filter fun j => j ≤ r := by ext; simp
  rw [finish, hh, he, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ≤ r <;> simp [hj]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Scan
end
