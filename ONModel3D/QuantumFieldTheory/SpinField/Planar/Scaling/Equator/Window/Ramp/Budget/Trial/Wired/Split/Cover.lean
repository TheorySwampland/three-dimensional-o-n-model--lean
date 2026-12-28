module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Split.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Split.Two
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Patch.Field

/-! Cover the ordered pair of field endpoints. Each selected pair
keeps its actual field strengths, while the unused support can be
erased. There is no multiplicity loss for overlapping patches. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Split

open Finset
open Thermal.Ring.Patch (field)

variable {V E I : Type} [Fintype V] [Fintype E] [DecidableEq V] [Fintype I]
    (G : NonGaussian.Bridge.Graph V E) (x : V) {f a : V → ℝ} {t : ℝ}

theorem mass_le (hf : 0 ≤ f) (ha : 0 ≤ a) (h : a ≤ f) {y z : V}
    (hy : a y = f y) (hz : a z = f z) :
    mass G hf x y z ≤ mass G ha x y z := by
  rw [mass,mass,hy,hz]
  exact mul_le_mul_of_nonneg_left (pair_le G hf ha h x y z)
    (mul_nonneg (div_nonneg (hf y) zero_le_two) (div_nonneg (hf z) zero_le_two))

theorem cover (hf : 0 ≤ f) {u : I → V → ℝ} (hu : ∀ i, 0 ≤ u i) (hle : ∀ i, u i ≤ f)
    (hc : ∀ y z, f y ≠ 0 → f z ≠ 0 → ∃ i, u i y = f y ∧ u i z = f z) :
    second G hf x ≤ ∑ i, second G (hu i) x := by
  simp_rw [total]
  rw [sum_comm (s := univ (α := I))]
  refine sum_le_sum fun y _ => ?_
  rw [sum_comm (s := univ (α := I))]
  refine sum_le_sum fun z _ => ?_
  have hp (i : I) (_ : i ∈ univ) := nonneg G (hu i) x y z
  by_cases hy : f y = 0
  · exact le_trans (by simp [mass,hy] : mass G hf x y z ≤ 0) (sum_nonneg hp)
  by_cases hz : f z = 0
  · exact le_trans (by simp [mass,hz] : mass G hf x y z ≤ 0) (sum_nonneg hp)
  obtain ⟨i,hi,hj⟩ := hc y z hy hz
  exact (mass_le G x hf (hu i) (hle i) hi hj).trans (single_le_sum hp (mem_univ i))

omit [Fintype V] in
theorem field_nonneg (S : Finset V) (ht : 0 ≤ t) : 0 ≤ field S t :=
  fun _ => ite_nonneg ht le_rfl

theorem cover_field (B : Finset V) (F : I → Finset V)
    (hF : ∀ i, F i ⊆ B) (hc : ∀ y ∈ B, ∃ i, y ∈ F i) (ht : 0 ≤ t) :
    second G (field_nonneg B ht) x ≤ ∑ i, ∑ j, second G (field_nonneg (F i ∪ F j) ht) x := by
  let D := fun p : I × I => F p.1 ∪ F p.2
  have hd (p : I × I) : D p ⊆ B := union_subset (hF _) (hF _)
  rw [← Fintype.sum_prod_type']
  refine cover G x (field_nonneg B ht) (fun p => field_nonneg (D p) ht) ?_ ?_
  · intro p y
    by_cases hy : y ∈ D p
    · simp [field,hy,hd p hy]
    rw [field,ite_eq_right hy]
    exact field_nonneg B ht y
  intro y z hy hz
  have hy' : y ∈ B := by by_contra h; exact hy (ite_eq_right h)
  have hz' : z ∈ B := by by_contra h; exact hz (ite_eq_right h)
  obtain ⟨i,hi⟩ := hc y hy'
  obtain ⟨j,hj⟩ := hc z hz'
  exact ⟨(i,j),by simp [D,field,hi,hj,hy',hz']⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Split
