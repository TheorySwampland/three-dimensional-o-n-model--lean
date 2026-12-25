module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Face.Radius
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Geometry

/-! The tested one-face inequality from sector/fold.md (2). Both the
diagonal loss and the surviving response refer to the same near-side
radii. Their finite set of matrix entries has a common free-volume limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint

open Filter MeasureTheory NonGaussian Bridge
open Bridge.Prediction (Side face)
open StatisticalMechanics.Directional (adjacent)
open NonGaussian.Threshold (betaChi_pos)
open scoped Topology

namespace Face

variable (R : ℕ) (e : Side) (n : ℕ)
local notation "Λ" => Geometry.volume R e n
local notation "F" => Geometry.fold R e n
local notation "g" => freeGraph betaChi_pos.le Λ

/-- The loss identity also holds on the mirror itself. There the two
endpoints coincide, so the full two-point function equals one. -/
private theorem loss (i : ↥Λ) (hf : ¬Fold.near F i → (F).mirror i = i) :
    1 - entry F i.val i.val (Fold.difference F g) =
      freeResponse betaChi_pos.le Λ i.val (mirror R e i.val) := by
  rw [← Geometry.mirror_val i, freeResponse, dite_eq_left ⟨i.property, ((F).mirror i).property⟩]
  by_cases h : Fold.near F i
  · rw [entry_near F i i h h, Fold.difference, response_self g zero_le_one]
    exact sub_sub_cancel _ _
  · rw [entry_outside F i h, hf h, response_self g zero_le_one, sub_zero]
    rfl

private theorem surviving (i j : ↥Λ) (hi : Fold.near F i) (hj : Fold.near F j) :
    entry F i.val j.val (Fold.difference F g) =
      freeResponse betaChi_pos.le Λ i.val j.val -
        freeResponse betaChi_pos.le Λ i.val (mirror R e j.val) := by
  rw [entry_near F i j hi hj, Fold.difference, freeResponse, dite_eq_left ⟨i.property, j.property⟩,
    ← Geometry.mirror_val j, freeResponse, dite_eq_left ⟨i.property, ((F).mirror j).property⟩]

private theorem finite (hc : Fold.Comparison F g) {c d : ℝ} {A B : Site → Site → ℝ}
    (hB : ∀ x ∈ box R, ∀ y ∈ adjacent x, 0 ≤ B x y)
    (hd : ∀ t : Site → ℝ, 0 ≤ t → t ≤ 1 → (∀ y ∈ face 0 R e, t y = 0) →
      d ≤ c * (1 - t 0) + ∑ x ∈ box R, ∑ y ∈ adjacent x,
        (A x y * (1 - t y) + B x y * inside R t x)) :
    d ≤ c * freeResponse betaChi_pos.le Λ 0 (mirror R e 0) +
      ∑ x ∈ box R, ∑ y ∈ adjacent x,
        (A x y * freeResponse betaChi_pos.le Λ y (mirror R e y) +
          B x y * (freeResponse betaChi_pos.le Λ 0 x -
            freeResponse betaChi_pos.le Λ 0 (mirror R e x))) := by
  have hΛ := Geometry.subset R e n
  have hcost : d ≤ cost F R c A B (Fold.difference F g) := by
    refine compare hc hB fun t h0 h1 => ?_
    have hz (y) (hy : y ∈ face 0 R e) : radius F t y = 0 :=
      radius_zero F t fun h => Geometry.not_near_face (i := ⟨y, h⟩) hy
    refine (hd (radius F t) (radius_nonneg F t h0) (radius_le F t h1) hz).trans ?_
    simp only [cost, entry_response_self F g t h0]
    refine add_le_add le_rfl (Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (inside_le F t hΛ (fun _ h => Geometry.near_box h) h0 x hx) (hB _ hx _ hy))
  have ho : (0 : Site) ∈ box R := by simp [box, Fintype.mem_piFinset]
  let a : ↥Λ := ⟨0, hΛ ho⟩
  have ha : Fold.near F a := Geometry.near_box ho
  refine hcost.trans_eq (congrArg₂ (· + ·) (congrArg (c * ·)
    (loss R e n a (fun h => (h ha).elim))) ?_)
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
  let i : ↥Λ := ⟨x, hΛ hx⟩
  let j : ↥Λ := ⟨y, Geometry.adjacent_mem e n hx hy⟩
  exact congrArg₂ (· + ·)
    (congrArg (A x y * ·) (loss R e n j (Geometry.fixed_of_adjacent hy hx)))
    (congrArg (B x y * ·) (surviving R e n a i ha (Geometry.near_box hx)))

end Face

/-- Exhaust the symmetric regions for one fixed side and one fixed family
of costs. Only the coefficients multiplying the surviving responses need
a sign because the diagonal loss has an exact reflection identity. -/
theorem faceBound_of_comparison {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν)
    (hc : ∀ {I E : Type} [Fintype I] [Fintype E] (F : Position.Fold I) (g : Bridge.Graph I E),
      Fold.Symmetric F g → Fold.Comparison F g) : FaceBound ν := by
  intro R e c A B _ _ hB d hd
  have ht (x y : Site) :
      Tendsto (fun n => freeResponse betaChi_pos.le (Geometry.volume R e n) x y)
        atTop (𝓝 (twoPoint ν (y - x))) := by
    rw [StatisticalMechanics.free_unique hν Threshold.free_at_chi]
    exact tendsto_freeResponse betaChi_pos.le (Geometry.covers R e) x y
  have ho (y) := ht 0 y
  simp only [sub_zero] at ho
  refine ge_of_tendsto' (((ho (mirror R e 0)).const_mul c).add
    (tendsto_finsetSum (box R) fun x _ => tendsto_finsetSum (adjacent x) fun y _ =>
      ((ht y (mirror R e y)).const_mul (A x y)).add
        (((ho x).sub (ho (mirror R e x))).const_mul (B x y)))) ?_
  exact fun n => Face.finite R e n (hc _ _ (Geometry.symmetric R e n)) hB hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint
end
