module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Heated

/-! Uniform response between a bounded cluster of sources and a separated
second cluster. Only the ratio of the diameter to the separation enters. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle

theorem uniformCross_patches {r d : ℕ} (hr : 1 ≤ r) {C : ℝ} (hC : 0 ≤ C)
    (h : UniformCross (box (4*r)) (box r) (cubeWall (4*r)) C)
    (c : Site) (D S T : Finset Site) (hS : ∀ x ∈ S, x - c ∈ box (d * (r+1)))
    (hsep : ∀ x ∈ S, ∀ y ∈ T, y - x ∉ box (4*r)) :
    UniformCross D S T (((2*d+1 : ℕ)^3 : ℕ) * C) := by
  have hu (i : ↥(S.image (Patch.index c r))) : UniformCross D T (Patch.piece S c r i) C := by
    obtain ⟨x,hx,hclose⟩ := Patch.center i
    exact uniformCross_swap (uniformCross_exterior hr h x _ _ _ hclose
      (hsep x (Patch.subset i hx)))
  have ha := uniformCross_cover (Patch.piece S c r) Patch.subset (Patch.cover c r) hu
  exact (uniformCross_swap ha).mono
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Patch.count hS)) hC)

theorem uniformCross_separated (h : Current.BoundedTwist) (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 1 ≤ r → ∀ (c : Site) (D S T : Finset Site),
      (∀ x ∈ S, ‖x - c‖ ≤ (d : ℝ) * r) →
      (∀ x ∈ S, ∀ y ∈ T, (4 : ℝ) * r < ‖y - x‖) → UniformCross D S T C := by
  obtain ⟨C,hC,hinner⟩ := uniformCross_inner_all h
  refine ⟨(((2*d+1 : ℕ)^3 : ℕ) * C), by positivity, ?_⟩
  intro r hr c D S T hS hsep
  refine uniformCross_patches hr hC.le (hinner r hr) c D S T ?_ ?_
  · intro x hx
    apply box_le_box (Nat.mul_le_mul_left d (Nat.le_succ r))
    simpa [Critical.mem_box_norm] using hS x hx
  · intro x hx y hy hmem
    apply (hsep x hx y hy).not_ge
    simpa [Critical.mem_box_norm] using hmem

/-- The separation scale need not be integral. The comparison constant
is uniform in that scale, in the ambient volume and in the source sizes. -/
theorem uniformCross_ratio (h : Current.BoundedTwist) {a : ℝ} (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 5 ≤ s → ∀ (c : Site) (D S T : Finset Site),
      (∀ x ∈ S, ‖x - c‖ ≤ a * s) →
      (∀ x ∈ S, ∀ y ∈ T, s ≤ ‖y - x‖) → UniformCross D S T C := by
  obtain ⟨C,hC,hbound⟩ := uniformCross_separated h ⌈a * 10⌉₊
  refine ⟨C,hC,?_⟩
  intro s hs c D S T hS hsep
  let r := ⌊s / 5⌋₊
  have hr : 1 ≤ r := Nat.floor_pos.mpr (by linarith)
  have h₁ : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h₂ : (r : ℝ) ≤ s / 5 := Nat.floor_le (by linarith)
  have h₃ : s / 5 < (r : ℝ) + 1 := Nat.lt_floor_add_one _
  refine hbound r hr c D S T ?_ ?_
  · intro x hx
    refine (hS x hx).trans ?_
    calc
      a * s ≤ a * (10 * r) := mul_le_mul_of_nonneg_left (by linarith) ha
      _ = a * 10 * r := (mul_assoc _ _ _).symm
      _ ≤ (⌈a * 10⌉₊ : ℝ) * r :=
        mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg r)
  · intro x hx y hy
    exact lt_of_lt_of_le (by linarith) (hsep x hx y hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle
end
