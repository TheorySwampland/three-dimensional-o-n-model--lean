module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Face.Pay
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Volume

/-! Extend a family of squared radii by zero outside the near half of
the graph. All bonds meeting the complement then drop out of the weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Face

open NonGaussian Bridge
open NonGaussian.Threshold (betaChi_pos)

variable {Λ : Finset Site} {R : ℕ} (F : Position.Fold ↥Λ)
  {E : Type} [Fintype E] (g : Bridge.Graph ↥Λ E) (t : ↥Λ → ℝ)

def radius (x : Site) : ℝ :=
  if hx : x ∈ Λ then if Fold.near F ⟨x, hx⟩ then t ⟨x, hx⟩ else 0 else 0

theorem radius_nonneg (h0 : 0 ≤ t) : 0 ≤ radius F t := by
  intro x
  change 0 ≤ radius F t x
  unfold radius
  split_ifs
  · exact h0 _
  · exact le_rfl
  · exact le_rfl

theorem radius_le (h1 : t ≤ 1) : radius F t ≤ 1 := by
  intro x
  change radius F t x ≤ 1
  unfold radius
  split_ifs
  · exact h1 _
  · exact zero_le_one
  · exact zero_le_one

theorem radius_zero {x : Site} (hx : ∀ h : x ∈ Λ, ¬Fold.near F ⟨x, h⟩) :
    radius F t x = 0 := by
  unfold radius
  split
  · exact ite_eq_right (hx _)
  · rfl

theorem radius_val (i : ↥Λ) :
    radius F t i.val = if Fold.near F i then t i else 0 := by
  rw [radius, dite_eq_left i.property]

/-- The loss uses the diagonal of precisely the same matrix as the
surviving two-point terms. -/
theorem entry_response_self (h0 : 0 ≤ t) (x : Site) :
    entry F x x (response (Fold.interior F g) t) = radius F t x := by
  by_cases hx : x ∈ Λ
  · let i : ↥Λ := ⟨x, hx⟩
    change entry F i.val i.val _ = radius F t i.val
    rw [radius_val]
    by_cases hn : Fold.near F i
    · rw [entry_near F i i hn hn, response_self _ h0, ite_eq_left hn]
    · rw [entry_outside F i hn, ite_eq_right hn]
  · simp [entry, radius, hx]

omit [Fintype E] in
private theorem weaken :
    g.weaken (fun i => radius F t i.val) = (Fold.interior F g).weaken t := by
  funext e
  simp only [Graph.weaken, radius_val, Fold.interior]
  by_cases hl : Fold.near F (g.left e) <;> by_cases hr : Fold.near F (g.right e) <;>
    simp [hl, hr]

private theorem response_near (i j : ↥Λ) (hi : Fold.near F i) (hj : Fold.near F j) :
    response g (fun z => radius F t z.val) i j =
      entry F i.val j.val (response (Fold.interior F g) t) := by
  rw [entry_near F i j hi hj, response, response, weaken, radius_val, radius_val,
    ite_eq_left hi, ite_eq_left hj]
  rfl

/-- The cost in the smaller cube is bounded by the finite graph cost
because all edges with both endpoints in the cube are near edges. -/
theorem inside_le (hΛ : box R ⊆ Λ) (hn : ∀ i : ↥Λ, i.val ∈ box R → Fold.near F i)
    (h0 : 0 ≤ t) (x : Site) (hx : x ∈ box R) :
    inside R (radius F t) x ≤
      entry F 0 x (response (Fold.interior F (freeGraph betaChi_pos.le Λ)) t) := by
  have hz : (0 : Site) ∈ box R := by simp [box, Fintype.mem_piFinset]
  rw [inside, dite_eq_left ⟨hz, hx⟩]
  exact (response_subset betaChi_pos.le hΛ (radius F t) (radius_nonneg F t h0)
    ⟨0, hΛ hz⟩ ⟨x, hΛ hx⟩ hz hx).trans_eq
      (response_near F _ t _ _ (hn _ hz) (hn _ hx))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Face
end
