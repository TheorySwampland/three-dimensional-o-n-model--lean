module

public import ONModel3D.StatisticalMechanics.Stiffness.Deficit.Static
public import ONModel3D.StatisticalMechanics.Stiffness.Deficit.Tower
public import ONModel3D.StatisticalMechanics.Stiffness.Deficit.Embed

/-! The curvature of a long column in a homogeneous field. The time bonds of the
column form a translate of a block, so the contact terms minus the mean square
of the current are at least the volume times the stiffness in the field. The
error is a constant times the square of the section and does not depend on the
field, uniform-phase-diagram/ordering/deficit.md, equation (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit

open Filter MeasureTheory PhaseDiagram
open FixedCenter.Large (wedge contact)
open Slab (fieldStiffness)
open Twist (IsMirrored)

variable {N : ℕ+} {i j : Fin N} {β h : ℝ} {L n : ℕ}


/-- The first site of a time bond of the column. -/
def foot (b : Fin n × FixedCenter.Large.Cylinder.Plate 0 L) : Site := spot (b.1.castSucc, b.2)

theorem foot_injective : Function.Injective (foot (L := L) (n := n)) := fun a b h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.mp (spot_injective h)
  exact Prod.ext (Fin.castSucc_injective _ h1) h2

/-- The corner of the section. -/
def corner (L : ℕ) : Site := fun k => if k = 0 then 0 else -(L:ℤ)

/-- The side lengths of the set of time bonds. -/
def lengths (L n : ℕ) (k : Fin 3) : ℕ := if k = 0 then n else 2 * L + 1

theorem image_foot : Finset.univ.image (foot (L := L) (n := n)) =
    (brick (lengths L n)).image fun x => x + corner L := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_image.mpr ⟨foot b - corner L, mem_brick.mpr fun k => ?_, sub_add_cancel _ _⟩
    rw [Pi.sub_apply]
    by_cases hk : k = 0
    · have h1 := b.1.isLt
      have h2 : foot b 0 = b.1.val := spot_zero _
      rw [hk, h2]
      simp only [corner, lengths, ite_true]
      omega
    · have h1 := (FixedCenter.Large.Cylinder.mem_face.mp b.2.property).1 k
      rw [show foot b k = b.2.val k from spot_other _ hk]
      simp only [corner, lengths, ite_eq_right hk]
      omega
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have h1 := mem_brick.mp hy
    have h0 := h1 0
    simp only [lengths, ite_true] at h0
    have hp : (fun k => if k = 0 then 0 else y k - L : Site) ∈ LayerChain.face 0 L := by
      refine FixedCenter.Large.Cylinder.mem_face.mpr ⟨fun k => ?_, by simp⟩
      by_cases hk : k = 0
      · simp only [ite_eq_left hk]
        omega
      · have h2 := h1 k
        simp only [lengths, ite_eq_right hk] at h2
        simp only [ite_eq_right hk]
        omega
    refine Finset.mem_image.mpr ⟨(⟨(y 0).toNat, by omega⟩, ⟨_, hp⟩), Finset.mem_univ _, ?_⟩
    funext k
    by_cases hk : k = 0
    · rw [hk, foot, spot_zero]
      simp only [Fin.val_castSucc, corner, Pi.add_apply, ite_true]
      omega
    · rw [foot, spot_other _ hk]
      simp only [corner, Pi.add_apply, ite_eq_right hk]
      omega

/-- The current of the time bonds of the column. -/
def columnCurrent (β : ℝ) (i j : Fin N) (L n : ℕ) (σ : SpinConfiguration N) : ℝ :=
  ∑ b : Fin n × FixedCenter.Large.Cylinder.Plate 0 L,
    β * wedge i j (σ (foot b)) (σ (foot b + Pi.single 0 1))

theorem columnCurrent_eq (σ : SpinConfiguration N) : columnCurrent β i j L n σ =
    blockCurrent β (basicRotation i j) ((brick (lengths L n)).image fun x => x + corner L) σ := by
  classical
  rw [← image_foot, blockCurrent, Finset.sum_image foot_injective.injOn]
  simp only [link_basic, columnCurrent]

theorem continuous_columnCurrent : Continuous (columnCurrent (N := N) β i j L n) := by
  rw [funext columnCurrent_eq]
  exact continuous_blockCurrent _

theorem integral_columnCurrent {ν : ProbabilityMeasure (SpinConfiguration N)}
    (ht : IsTranslationInvariant ν) : (∫ σ, columnCurrent β i j L n σ ^ 2 ∂ν.toMeasure) =
      blockMean β ν (basicRotation i j) (lengths L n) := by
  classical
  have hi := add_left_injective (corner L)
  rw [blockMean_eq ht]
  simp only [columnCurrent_eq, sq]
  rw [integral_block_mul ht, Finset.sum_image hi.injOn]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_image hi.injOn]
  simp only [add_sub_add_right_eq_sub]

/-- The contact mean of a time bond in the field. -/
def fieldContact (β : ℝ) (i j : Fin N) (h : ℝ) : ℝ :=
  ∫ σ, contact i j (σ 0) (σ (Pi.single 0 1)) ∂(fieldPhase β i h).toMeasure

/-- The curvature of the column in the field state. -/
theorem column_curvature_ge (h2 : 2 ≤ N.val) (hβ : 0 < β) (hh : 0 < h) (hij : i ≠ j)
    (hn : 0 < n) : (n * (2 * L + 1)^2 : ℝ) * fieldStiffness β i j h -
      256 * Twist.IsPositive.decayConst * β * (2 * L + 1)^4 ≤
        (n * (2 * L + 1)^2 : ℝ) * (β * fieldContact β i j h) -
          ∫ σ, columnCurrent β i j L n σ ^ 2 ∂(fieldPhase β i h).toMeasure := by
  have hr := isMirrored_fieldPhase (i := i) h2 hβ hh
  have h1 := blockMean_le (T := basicRotation i j) hr (summable_fieldCorr h2 hβ hh hij)
    (abs_fieldCorr_le h2 hβ hh hij) (a := lengths L n) fun k => by
      unfold lengths
      split_ifs <;> omega
  have h3 := mul_le_mul_of_nonneg_left (fieldStiffness_le_static h2 hβ hh hij)
    (by positivity : (0:ℝ) ≤ n * (2 * L + 1)^2)
  rw [integral_columnCurrent hr.stationary]
  have e0 : ((lengths L n 0 : ℕ) : ℝ) = n := rfl
  have e1 : ((lengths L n 1 : ℕ) : ℝ) = 2 * L + 1 := by simp [lengths]
  have e2 : ((lengths L n 2 : ℕ) : ℝ) = 2 * L + 1 := by simp [lengths]
  rw [e0, e1, e2] at h1
  change _ ≤ _ * ∑' z, fieldCorr β i j h z + _ at h1
  change _ ≤ _ * (β * fieldContact β i j h - _) at h3
  linarith only [h1, h3]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit
end
