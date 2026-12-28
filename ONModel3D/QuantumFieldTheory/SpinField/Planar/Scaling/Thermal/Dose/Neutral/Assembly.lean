module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Compression
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Angular

/-! Generate the neutral cone directly from the projected readings.
The rotation test is made only on those readings, and both types of
insertion can be supplied by smooth finite-graph magnetic mixtures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral

open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E}

/-- The closed convex cone spanned by the measured projections. -/
def generated (S : Set E) : ProperCone ℝ E :=
  ProperCone.innerDual (ProperCone.innerDual S : Set E)

theorem generates (S : Set E) : Generates (generated S) S := by
  constructor
  · intro y hy
    refine ProperCone.mem_innerDual.mpr fun x hx => ?_
    rw [real_inner_comm]
    exact ProperCone.mem_innerDual.mp hx hy
  · intro x hx y hy
    exact ProperCone.mem_innerDual.mp hy
      (ProperCone.mem_innerDual.mpr fun z hz => by rw [real_inner_comm]; exact hx z hz)

/-- Invariance on generators passes to the closed cone. -/
def rotations (R : Fin 3 → E ≃ₗᵢ[ℝ] E)
    (ht : ∀ i x, R i (R i x) = x) (hc : ∀ x, R 2 x = R 0 (R 1 x))
    (hs : ∀ i x, x ∈ S → R i x ∈ S) : Turns (generated S) where
  move := R
  twice := ht
  compose := hc
  preserve i y hy := by
    refine ProperCone.mem_innerDual.mpr fun x hx => ?_
    have he : ⟪x,R i y⟫_ℝ = ⟪R i x,y⟫_ℝ := by
      simpa only [ht] using ((R i).inner_map_map x (R i y)).symm
    rw [he]
    refine ProperCone.mem_innerDual.mp hy (ProperCone.mem_innerDual.mpr fun z hz => ?_)
    have hh : ⟪z,R i x⟫_ℝ = ⟪R i z,x⟫_ℝ := by
      simpa only [ht] using ((R i).inner_map_map z (R i x)).symm
    rw [hh]
    exact ProperCone.mem_innerDual.mp hx (hs i z hz)


/-- Orthogonal tests suffice for the totality condition. -/
theorem total_of_orthogonal {I : ℕ → Type} (state : ∀ k, I k → E)
    (h : ∀ x, (∀ k i, ⟪x,state k i⟫_ℝ = 0) → x = 0) :
    Submodule.span ℝ {x | ∃ k i, state k i = x} = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff]
  refine eq_bot_iff.mpr fun x hx => ?_
  rw [Submodule.mem_bot]
  refine h x fun k i => ?_
  rw [real_inner_comm]
  exact hx _ (Submodule.subset_span ⟨k,i,rfl⟩)

/-- Construct the first-band data without a cone assumption, a
pointwise insertion polynomial or an angular asymptotic estimate. -/
def data {Δ d M : ℝ} (P : Projection S)
    (R : Turns (generated S)) (s : E) (hs : ∀ i, R.move i s = s) (ha : ‖s‖^2 ≤ M)
    (I : ℕ → Type) (state : ∀ k, I k → E)
    (hp : ∀ k i, state k i ∈ S) (hd : ∀ i, ∃ a : ℝ, state 0 i = a • s)
    (ht : ∀ x, (∀ k i, ⟪x,state k i⟫_ℝ = 0) → x = 0)
    (hi : ∀ k i, ∃ (q : I 0) (p : I k) (a b : ℝ) (z : E), a ≠ 0 ∧ z ∈ S ∧
      Nonempty (Replica.Insert (generated S) (state 0 q) (state k p) (state (k+1) i) z a b))
    (F : Fin 3 → ℕ → Bool → MatrixElement E)
    (hF : ∀ i, Angular.Pairing R i s Δ d (F i))
    (hW : ∀ i k b, Replica.Smooth (generated S) S (F i k b)) : Data E Δ d M where
  cone := generated S
  family := S
  projected := P
  generates := generates S
  turns := R
  dipole := s
  fixed := hs
  atom := ha
  words := Replica.words I state (fun k i => (generates S).inside (hp k i))
    hd (total_of_orthogonal state ht) (by
      intro k i
      obtain ⟨q,p,a,b,z,ha,hz,h⟩ := hi k i
      exact ⟨q,p,a,b,z,ha,(generates S).inside hz,h⟩)
  axis := axisOfPair F hF fun i k b => (hW i k b).compress (generates S)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral
end
