module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Definition

/-! The loss on each interior site is a linear test of the same
reflecting face as the ordered edges. Assign each nonzero site's weight
to one incoming edge. The distinguished term of the face estimate
handles the origin, including when the box has radius zero. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop

open NonGaussian Bridge.Prediction Scaling.Endpoint
open StatisticalMechanics.Directional (adjacent mem_adjacent adjacent_symm)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)

variable {ν : State} {R : ℕ}

private theorem incoming (z : Site) (hz : z ∈ (box R).erase 0) :
    ∃ x ∈ box R, z ∈ adjacent x := by
  obtain ⟨hn,hz⟩ := Finset.mem_erase.mp hz
  obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := not_forall.mp (mt funext hn)
  rw [box_mem_iff] at hz
  rcases lt_or_gt_of_ne hi with h|h
  · refine ⟨z + Pi.single i 1, ?_, adjacent_symm (mem_adjacent.mpr ⟨i,.inl rfl⟩)⟩
    rw [box_mem_iff]
    intro j
    by_cases he : j = i
    · subst j
      rw [Pi.add_apply,Pi.single_eq_same]
      specialize hz i
      omega
    · simpa [he] using hz j
  · refine ⟨z - Pi.single i 1, ?_, adjacent_symm (mem_adjacent.mpr ⟨i,.inr rfl⟩)⟩
    rw [box_mem_iff]
    intro j
    by_cases he : j = i
    · subst j
      rw [Pi.sub_apply,Pi.single_eq_same]
      specialize hz i
      omega
    · simpa [he] using hz j

private theorem transfer (R : ℕ) (f : Site → ℝ) (hf : ∀ y ∈ box R, 0 ≤ f y) :
    ∃ F : Site → Site → ℝ, (∀ x y, 0 ≤ F x y) ∧ ∀ g : Site → ℝ,
      (∑ y ∈ box R, f y * g y) = f 0 * g 0 +
        ∑ x ∈ box R, ∑ y ∈ adjacent x, F x y * g y := by
  choose! p hp hq using incoming (R := R)
  let F (x y : Site) := ∑ z ∈ (box R).erase 0, if x = p z ∧ y = z then f z else 0
  refine ⟨F, fun x y => Finset.sum_nonneg fun z hz => ?_, fun g => ?_⟩
  · split
    · exact hf z (Finset.mem_of_mem_erase hz)
    · exact le_rfl
  · rw [← Finset.add_sum_erase _ _ (show (0 : Site) ∈ box R by simp [box_mem_iff])]
    congr 1
    simp only [F,Finset.sum_mul]
    simp_rw [Finset.sum_comm (t := (box R).erase 0)]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [Finset.sum_eq_single_of_mem (p z) (hp z hz) (fun x _ h => by simp [h]),
      Finset.sum_eq_single_of_mem z (hq z hz) (fun y _ h => by simp [h])]
    simp

/-- Simultaneous site and edge tests of one face. -/
theorem weighted (hf : FaceBound ν) (R : ℕ) (e : Side)
    (f : Site → ℝ) (A B : Site → Site → ℝ)
    (hf₀ : ∀ y ∈ box R, 0 ≤ f y)
    (hA : ∀ x ∈ box R, ∀ y ∈ adjacent x, 0 ≤ A x y)
    (hB : ∀ x ∈ box R, ∀ y ∈ adjacent x, 0 ≤ B x y)
    (d : ℝ) (hd : ∀ t : Site → ℝ, 0 ≤ t → t ≤ 1 → (∀ y ∈ face 0 R e, t y = 0) →
      d ≤ (∑ y ∈ box R, f y * (1 - t y)) + ∑ x ∈ box R, ∑ y ∈ adjacent x,
        (A x y * (1 - t y) + B x y * inside R t x)) :
    d ≤ (∑ y ∈ box R, f y * twoPoint ν (mirror R e y - y)) +
      ∑ x ∈ box R, ∑ y ∈ adjacent x,
        (A x y * twoPoint ν (mirror R e y - y) +
          B x y * (twoPoint ν x - twoPoint ν (mirror R e x))) := by
  obtain ⟨F,hF,he⟩ := transfer R f hf₀
  have merge (g u : Site → ℝ) :
      (∑ y ∈ box R, f y * g y) +
          (∑ x ∈ box R, ∑ y ∈ adjacent x, (A x y * g y + B x y * u x)) =
        f 0 * g 0 + ∑ x ∈ box R, ∑ y ∈ adjacent x,
          ((F x y + A x y) * g y + B x y * u x) := by
    rw [he,add_assoc]
    simp only [add_mul,add_assoc,Finset.sum_add_distrib]
  rw [merge (fun y => twoPoint ν (mirror R e y - y))
    (fun x => twoPoint ν x - twoPoint ν (mirror R e x)), sub_zero]
  refine hf R e (f 0) (fun x y => F x y + A x y) B (hf₀ _ (by simp [box_mem_iff]))
    (fun x hx y hy => add_nonneg (hF x y) (hA x hx y hy)) hB d ?_
  intro t h₀ h₁ h₂
  exact (hd t h₀ h₁ h₂).trans_eq (merge (fun y => 1 - t y) (inside R t))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop
