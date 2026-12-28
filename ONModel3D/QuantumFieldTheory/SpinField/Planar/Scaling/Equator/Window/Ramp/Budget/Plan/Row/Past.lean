module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row.Magnetic

/-! Restrict the deterministic pair and boundary sums to the old
windows inside the current wall. The diagonal is removed only from
the matrix of the old magnetic reports. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row

open Finset Scale
open NonGaussian.Threshold (axial axial_nonneg)
open Trial.Magnetic (Tag)

variable {ν : State} {R : ℕ} {N : ℝ} {t : Grid ν R N}
    {W : Finset Site} {ω : t.Ω W} {z : t.Stops W}
    {b : ↥(t.B W)} {A : Finset Tag} {S : Finset ↥(t.B W)} {i : ℕ}

theorem record_le (h : A ⊆ t.record W ω z S) (F : Tag → ℝ) (hf : ∀ j, 0 ≤ F j) :
    (∑ j ∈ A, F j) ≤ ∑ a ∈ S, F (t.tag W ω a (z a).val) := by
  refine (sum_le_sum_of_subset_of_nonneg h (fun j _ _ => hf j)).trans ?_
  rw [Grid.record,sum_image]
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => hf _)
  · exact fun _ _ _ _ he => (t.tag_index he).1

theorem erase_subset (h : A ⊆ t.record W ω z S) (a : ↥(t.B W)) :
    A.erase (t.tag W ω a (z a).val) ⊆ t.record W ω z (S.erase a) := by
  intro j hj
  obtain ⟨hne,hj'⟩ := mem_erase.mp hj
  obtain ⟨c,hc,hz,rfl⟩ := t.mem_record.mp (h hj')
  exact t.mem_record.mpr ⟨c,mem_erase.mpr ⟨fun e => hne (by rw [e]),hc⟩,hz,rfl⟩

theorem weight (h : A ⊆ t.record W ω z S) (d : ℕ) :
    (∑ j ∈ A, j.2.2^2 * axial ν d) ≤ ∑ a ∈ S, (t.strength (z a).val)^2 * axial ν d :=
  record_le h (fun j => j.2.2^2 * axial ν d)
    (fun _ => mul_nonneg (sq_nonneg _) (axial_nonneg t.resolution.growth.free _))

theorem old (h : A ⊆ t.record W ω z (t.past ω z i b)) :
    (∑ j ∈ A, ∑ k ∈ A.erase j, B ν j k ^ 2) ≤
      constant t.C ^ 2 * t.pairFee ω z i b := by
  refine (record_le h (fun j => ∑ k ∈ A.erase j, B ν j k ^ 2)
    (fun _ => sum_nonneg fun _ _ => sq_nonneg _)).trans ?_
  rw [Grid.pairFee,mul_sum]
  refine sum_le_sum fun a _ => ?_
  refine (record_le (Row.erase_subset h a) (fun k => B ν (t.tag W ω a (z a).val) k ^ 2)
    (fun _ => sq_nonneg _)).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun c _ => pair_entry t ω z a c

theorem trial (h : A ⊆ t.record W ω z (t.past ω z i b)) :
    (∑ j ∈ A, B ν (t.tag W ω b i) j ^ 2) ≤
      constant t.C ^ 2 * t.boundaryFee ω z i b := by
  refine (record_le h (fun j => B ν (t.tag W ω b i) j ^ 2)
    (fun _ => sq_nonneg _)).trans ?_
  rw [Grid.boundaryFee,mul_sum]
  exact sum_le_sum fun _ _ => trial_entry t ω b i _

theorem old_diagonal (h : A ⊆ t.record W ω z S) {j : Tag} (hj : j ∈ A) :
    B ν j j ≤ constant t.C * omega t.α (step t.J) N ^ 2 := by
  obtain ⟨c,_,_,rfl⟩ := t.mem_record.mp (h hj)
  exact diagonal t ω c _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row
