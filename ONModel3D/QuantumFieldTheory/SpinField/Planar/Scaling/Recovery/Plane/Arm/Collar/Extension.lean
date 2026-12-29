module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Entropy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Distant.Law

/-! # Extending a retained digit law to the distant record -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar

open Critical Filter MeasureTheory UniqueCFT.Entropy
open Scaling.Equator.Loop.Time.Light (Index Patch)
open Scaling.Equator.Loop.Time.Light.Wave (rest)
open Scaling.Equator.Plane (Bit data sample)
open scoped Classical Topology


open Finset
open Scaling.Equator.Loop.Time.Light.Wave (restrictBits)
open Scaling.Equator.Prior.Square (shannon)
open Hole.Entropy (factor conditional factor_nonneg sum_conditional)
local notation "Pattern" => UniqueCFT.Entropy.Pattern

variable {α : Type} [DecidableEq α] {X B D : Finset α}
    (μ : ProbabilityMeasure (α → Bool))

/-- Extend a retained pattern by the far digits conditioned only on
the retained part outside the hole. -/
def extension (X : Finset α) (_ : B ⊆ D) (w : Pattern D) : ℝ :=
  Hole.Entropy.factor μ (sdiff_subset : D \ B ⊆ D) (sdiff_subset : D \ ((D \ B) ∪ X) ⊆ D) w

theorem extension_nonneg (X : Finset α) (hB : B ⊆ D) (w : Pattern D) :
    0 ≤ extension μ X hB w :=
  factor_nonneg μ _ _ _

theorem extension_eq (hX : X ⊆ B) (hB : B ⊆ D) {w v : Pattern D}
    (h : rest X w = rest X v) :
    extension μ X hB w = extension μ X hB v := by
  exact congrArg₂ (conditional μ)
    (congrArg (restrictBits (sdiff_subset_sdiff_right D
      (subset_union_right : X ⊆ D \ B ∪ X))) h)
    (congrArg (restrictBits (sdiff_subset_sdiff_right D hX)) h)

private theorem retained_eq (hB : B ⊆ D) : D \ (D \ B) = B := by
  apply Finset.ext
  intro i
  have h := @hB i
  simp only [Finset.mem_sdiff]
  tauto

private theorem retained_without (hB : B ⊆ D) (X : Finset α) :
    D \ ((D \ B) ∪ X) = B \ X := by
  apply Finset.ext
  intro i
  have h := @hB i
  simp only [Finset.mem_sdiff,Finset.mem_union]
  tauto

theorem sum_extension (X : Finset α) (hB : B ⊆ D) (u : Pattern B → ℝ) :
    (∑ w : Pattern D, u (restrictBits hB w) * extension μ X hB w) =
    ∑ b : Pattern B, u b := by
  let F := D \ B
  let e := split (sdiff_disjoint.symm : Disjoint B F) (union_sdiff_of_subset hB)
  have hz : D \ (F ∪ X) ⊆ B :=
    (sdiff_subset_sdiff_right D subset_union_left).trans (retained_eq hB).subset
  have he (b : Pattern B) (f : Pattern F) :
      restrictBits hB (e.symm (b,f)) = b := congrArg Prod.fst (e.apply_symm_apply _)
  have hf (b : Pattern B) (f : Pattern F) :
      restrictBits (sdiff_subset : F ⊆ D) (e.symm (b,f)) = f :=
    congrArg Prod.snd (e.apply_symm_apply _)
  have he' (b : Pattern B) (f : Pattern F) :
      restrictBits (sdiff_subset : D \ (F ∪ X) ⊆ D) (e.symm (b,f)) = restrictBits hz b :=
    congrArg (restrictBits hz) (he b f)
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  simp only [extension, Hole.Entropy.factor, he, he', hf, ← mul_sum]
  let fF : Fintype (Pattern F) := by
    letI : DecidableEq α := Classical.decEq α
    infer_instance
  have hn : (∑ y ∈ @univ (Pattern F) fF, conditional μ (restrictBits hz b) y) = 1 :=
    sum_conditional μ (restrictBits hz b) F
  refine Eq.trans ?_ (mul_one (u b))
  apply congrArg (u b * ·)
  refine Eq.trans ?_ hn
  refine sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [mem_univ]

private theorem restricted_weight (hB : B ⊆ D) (w : Pattern D) :
    UniqueCFT.Entropy.weight μ (rest (D \ B) w) = UniqueCFT.Entropy.weight μ (restrictBits hB w) := by
  exact congrArg (fun A : {A : Finset α // A ⊆ D} => UniqueCFT.Entropy.weight μ (restrictBits A.2 w))
    (show (⟨D \ (D \ B), sdiff_subset⟩ : {A : Finset α // A ⊆ D}) = ⟨B, hB⟩ from
      Subtype.ext (retained_eq hB))

theorem extension_error (hX : X ⊆ B) (hB : B ⊆ D) :
    (∑ w : Pattern D, |UniqueCFT.Entropy.weight μ w - UniqueCFT.Entropy.weight μ (restrictBits hB w) * extension μ X hB w|) ≤
      2 * Real.sqrt (cmi (shannon μ) X (B \ X) (D \ B)) := by
  let F := D \ B
  have hx := hX.trans hB
  have hf : F ⊆ D := sdiff_subset
  have hd : Disjoint X F := sdiff_disjoint.symm.mono_left hX
  have he (w : Pattern D) : Law.splitWeight μ X F w =
      UniqueCFT.Entropy.weight μ (restrictBits hB w) * extension μ X hB w := by
    rw [Law.splitWeight_symm,Law.splitWeight_factor μ hf hx hd.symm,restricted_weight μ hB]
    rfl
  have h := Hole.Distant.l1_le_entropy (fun w : Pattern D => weight_nonneg μ w)
    (Law.splitWeight_nonneg μ X F) (sum_weight μ D) (Law.sum_splitWeight μ hx hf hd)
    (fun w hw => by
      rw [he]
      exact mul_pos (hw.trans_le (Hole.Entropy.weight_restrict_le μ hB w))
        (Hole.Entropy.factor_pos μ _ _ hw))
  rw [sum_log_splitWeight μ hx hf hd, Finset.union_comm X F, retained_without hB] at h
  simpa only [he] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar
end
