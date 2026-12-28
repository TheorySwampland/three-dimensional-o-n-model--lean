module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Field.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis


/-! # Translation covariance of block densities -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin


open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram NonGaussian

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s r : ℕ} {i j : Site}

/-- The covariance with the density pinned at the origin. -/
def D (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ) (i : Site) : ℝ :=
  ∫ σ, (H ν s 0 σ - 1) * (H ν s i σ - 1) ∂ν.toMeasure

@[simp] theorem center_zero (s : ℕ) : center s 0 = 0 := by simp [center]

theorem center_add (s : ℕ) (i j : Site) : center s (i + j) = center s i + center s j :=
  smul_add _ _ _

theorem center_sub (s : ℕ) (i j : Site) : center s (i - j) = center s i - center s j :=
  smul_sub _ _ _

theorem norm_center (s : ℕ) (i : Site) : ‖center s i‖ = 64 * s * ‖i‖ := by
  unfold center
  rw [← dist_zero_right,← natCast_zsmul i (64 * s),QFTInfra.LatticeMaximalCorrelation.dist_zsmul_zero]
  simp

theorem dist_center (s : ℕ) (i j : Site) :
    dist (center s i) (center s j) = 64 * s * dist i j := by
  rw [dist_eq_norm, dist_eq_norm i j, ← center_sub, norm_center]

theorem move_zero (A : Finset Site) : move 0 A = A := by
  ext x
  simpa using (mem_move (Λ := A) 0 x)

theorem mem_move_iff {A : Finset Site} {c x : Site} :
    x ∈ move c A ↔ x - c ∈ A := by
  simpa using (mem_move (Λ := A) c (x-c))

@[simp] theorem block_zero (s : ℕ) : block s 0 = box s := by
  rw [block, center_zero, move_zero]

namespace Field

theorem mass_move (D S T : Finset Site) (t : Circle) (c : Site) (σ : SpinConfiguration 2) :
    mass (move c D) (move c S) (move c T) t σ = mass D S T t (shift c σ) := by
  have ha (η : Pattern 2 D) :
      applyPins (move c D) (move c S) (move c T) t σ (movePattern 2 c D η) =
        movePattern 2 c D (applyPins D S T t (shift c σ) η) := by
    funext j
    obtain ⟨i, rfl⟩ := (moveIndex c D).surjective j
    simp only [applyPins,movePattern_apply,show (moveIndex c D i).val = c + i.val from rfl,
      mem_move,shift]
  rw [mass, ← integral_movePattern c D, mass]
  simp only [ha, XY.free_weight_move]

theorem raw_move (s : ℕ) (c : Site) (A : Finset Site) (t : Circle) (σ : SpinConfiguration 2) :
    raw s c (move c A) t σ = raw s 0 A t (shift c σ) := by
  have he : move c ∅ = ∅ := by simp [move]
  unfold raw outer wall
  rw [move_zero,move_zero,mass_move,← mass_move _ ∅ _ _ c σ,he]

end Field

theorem pin_move (hν : IsFreeBoundaryState betaChi ν)
    (s : ℕ) (c : Site) (A : Finset Site) (t : Circle) (σ : SpinConfiguration 2) :
    pin ν s c (move c A) t σ = pin ν s 0 A t (shift c σ) := by
  unfold pin
  simp only [Field.raw_move]
  have ht : MeasurePreserving (shift (N := 2) c) ν.toMeasure ν.toMeasure :=
    (Threshold.reflected hν).1.stationary c
  rw [ht.integral_comp
    ((continuous_shift (N := 2) c).measurableEmbedding (by
      intro x y hxy
      funext v
      simpa [shift] using congrFun hxy (v-c))) (Field.raw s 0 A t)]

theorem H_origin (hν : IsFreeBoundaryState betaChi ν)
    (s : ℕ) (i : Site) (σ : SpinConfiguration 2) :
    H ν s i σ = H ν s 0 (shift (center s i) σ) := by
  rw [H,block,pin_move hν,H,center_zero,block_zero]

theorem H_translate (hν : IsFreeBoundaryState betaChi ν) (s : ℕ)
    (i j : Site) (σ : SpinConfiguration 2) :
    H ν s i (shift (center s j) σ) = H ν s (j+i) σ := by
  rw [H_origin hν s i, H_origin hν s (j+i), center_add]
  congr 1
  funext x
  simp only [shift, add_assoc]

theorem D_sub (hν : IsFreeBoundaryState betaChi ν) (s : ℕ) (i j : Site) :
    D ν s (j-i) = ∫ σ, (H ν s i σ - 1) * (H ν s j σ - 1) ∂ν.toMeasure := by
  have ht : MeasurePreserving (shift (N := 2) (center s i)) ν.toMeasure ν.toMeasure :=
    (Threshold.reflected hν).1.stationary _
  have he : MeasurableEmbedding (shift (N := 2) (center s i)) :=
    (continuous_shift _).measurableEmbedding (by
      intro x y hxy
      funext v
      simpa [shift] using congrFun hxy (v-center s i))
  rw [D, ← ht.integral_comp he]
  simp only [H_translate hν, add_zero, add_sub_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin
end
