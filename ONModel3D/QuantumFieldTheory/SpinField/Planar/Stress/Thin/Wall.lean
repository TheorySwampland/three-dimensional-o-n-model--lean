module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Patch

/-! # Reduction from arbitrary supported fields to a single patch on a cube wall -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin


open StatisticalMechanics StatisticalMechanics.PhaseDiagram NonGaussian
open Angle

/-- An estimate only for the full concentric wall. -/
def SmallWall : Prop :=
  ∀ η : ℝ, 0 < η → ∃ M : ℕ, 1 ≤ M ∧
    ∀ (s R : ℕ), 1 ≤ s → M * s ≤ R →
      UniformCross (box R) (box s) (cubeWall R) (η * Real.sqrt ((s : ℝ) / R))

/-- A single patch may be chosen after the common strength is fixed. -/
def SmallPatch : Prop :=
  ∀ η : ℝ, 0 < η → ∃ M : ℕ, 1 ≤ M ∧
    ∀ (s R : ℕ), 1 ≤ s → M * s ≤ R →
      ∀ (A : Finset Site) (y : Site), A ⊆ cubeWall R → y ∈ cubeWall R →
        (∀ x ∈ A, ‖x - y‖ ≤ (R : ℝ)/200) →
          UniformCross (box R) (box s) A (η * Real.sqrt ((s : ℝ) / R))

theorem SmallPatch.wall (h : SmallPatch) : SmallWall := by
  obtain ⟨C,hC,hpick⟩ := exists_wall_patch
  intro η hη
  obtain ⟨M,hM,hbound⟩ := h (η / C) (by positivity)
  refine ⟨max 200 M,by omega,?_⟩
  intro s R hs hR t ht
  have hR' := (Nat.le_mul_of_pos_right (max 200 M) hs).trans hR
  obtain ⟨A,y,hA,hy,hxy,hcross⟩ := hpick R (by omega) (box R) (box s) t ht
  refine hcross.trans ((mul_le_mul_of_nonneg_left
    (hbound s R hs ((Nat.mul_le_mul_right s (le_max_right 200 M)).trans hR)
      A y hA hy hxy t ht) hC.le).trans_eq ?_)
  rw [← mul_assoc, mul_div_cancel₀ _ hC.ne']

private theorem shrink_shell {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 < v) (hw : 0 < w)
    (h : w ≤ 4*v) : Real.sqrt (u / v) ≤ 2 * Real.sqrt (u / w) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt (by positivity), ← mul_div_assoc]
  exact (div_le_div_iff₀ hv hw).mpr (by nlinarith only [mul_le_mul_of_nonneg_left h hu])

/-- Fill holes and pin the exterior one site inside the given distant radius. -/
theorem SmallWall.smallCross (h : SmallWall) : SmallCross := by
  intro η hη
  obtain ⟨M,hM,hbound⟩ := h (η/2) (by positivity)
  refine ⟨M+2,by omega,?_⟩
  intro s R hs hR c Λ S T hS hT t ht
  rw [Nat.add_mul] at hR
  have hM' := Nat.le_mul_of_pos_left s hM
  have hsep : s < R - 1 := by omega
  have hT' (x : Site) (hx : x ∈ T) : x - c ∉ box (R-1) := by
    intro hw
    have he := (hT x hx).trans (Critical.mem_box_norm.mp hw)
    have hle : R ≤ R-1 := Nat.cast_le.mp he
    omega
  have hb := uniformCross_exterior_of_lt hsep (hbound s (R-1) hs (by omega))
    c Λ S T (fun x hx => Critical.mem_box_norm.mpr (hS x hx)) hT' t ht
  have hw : 0 < R-1 := by omega
  have hr : 0 < R := by omega
  have hi := shrink_shell (Nat.cast_nonneg (α := ℝ) s)
    (Nat.cast_pos.mpr hw) (Nat.cast_pos.mpr hr) (by exact_mod_cast (show R ≤ 4*(R-1) by omega))
  exact hb.trans ((mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ η / 2)).trans_eq (by ring))

theorem SmallPatch.smallCross (h : SmallPatch) : SmallCross := h.wall.smallCross

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin
end
