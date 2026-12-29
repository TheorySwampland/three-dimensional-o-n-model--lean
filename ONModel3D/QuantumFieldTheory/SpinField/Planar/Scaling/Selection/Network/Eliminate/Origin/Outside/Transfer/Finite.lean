module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Transfer.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Finite.Resample
import Mathlib.Tactic.Ring

/-! Compare a full square-root table with the conditional lift of the
retained marginal from a second law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Transfer

open Matrix Finset MeasureTheory UniqueCFT.Entropy
open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Prior.Square (shannon)
open Recovery.Plane.Hole.Entropy (conditional conditional_nonneg sum_conditional)
open scoped Matrix.Norms.L2Operator Classical

variable {α : Type} [DecidableEq α] {s Y W D : Finset α}

def stateAt (μ : ProbabilityMeasure (α → Bool)) (D : Finset α) : EuclideanSpace ℂ (Pattern D) :=
  amplitude fun w => weight μ w

private theorem conditional_total (μ : ProbabilityMeasure (α → Bool)) {U : Finset α}
    (z : Pattern U) (X : Finset α) : ∑ x : Pattern X, conditional μ z x = 1 :=
  (congrArg (fun a : Fintype (Pattern X) => ∑ x ∈ @Finset.univ _ a, conditional μ z x)
    (Subsingleton.elim _ _)).trans (sum_conditional μ z X)

private theorem lift_error (μ ν : ProbabilityMeasure (α → Bool)) (hY : Y ⊆ W) (hW : W ⊆ D)
    {η ξ : ℝ} (hV : (∑ w : Pattern W, |weight μ w - weight ν w|) ≤ η)
    (hI : cmi (shannon μ) Y (W \ Y) (D \ W) ≤ ξ) :
    let q (z : Pattern (W \ Y)) (x : Pattern (D \ W)) := conditional μ z x
    ‖stateAt μ D - retainedLift hW q (stateAt ν W)‖ ≤ √η + √(2*√ξ) := by
  let q (z : Pattern (W \ Y)) (x : Pattern (D \ W)) := conditional μ z x
  let e := Mutual.subsetSplit hW
  let a (p : Pattern W × Pattern (D \ W)) := weight μ (e.symm p)
  let b (p : Pattern W × Pattern (D \ W)) := weight μ p.1 * q (Wave.rest Y p.1) p.2
  have hbase : (flat hW).symm (stateAt μ D) = amplitude a := by
    ext ⟨w,x⟩
    simp only [flat,LinearIsometryEquiv.piLpCongrLeft_symm,Equiv.symm_symm]
    rfl
  have hlift : lift (Wave.rest Y) q (stateAt μ W) = amplitude b := by
    ext ⟨w,x⟩
    change (Real.sqrt (weight μ w) : ℂ) * (Real.sqrt (q (Wave.rest Y w) x) : ℂ) =
      (Real.sqrt (weight μ w * q (Wave.rest Y w) x) : ℂ)
    rw [Real.sqrt_mul (weight_nonneg μ w),Complex.ofReal_mul]
  have htv : (∑ p, |a p-b p|) ≤ 2*√ξ :=
    resample_tv μ disjoint_sdiff_self_right (Finset.union_sdiff_of_subset hY)
      (Finset.union_sdiff_of_subset hW) sdiff_subset hI
  have hfull : ‖stateAt μ D - retainedLift hW q (stateAt μ W)‖ ≤ √(2*√ξ) := calc
    _ = ‖(flat hW).symm (stateAt μ D - retainedLift hW q (stateAt μ W))‖ :=
      ((flat hW).symm.norm_map _).symm
    _ = ‖amplitude a - amplitude b‖ := by
      rw [map_sub,retainedLift,LinearIsometryEquiv.symm_apply_apply,hbase,hlift]
    _ ≤ _ := (amplitude_dist (fun _ => weight_nonneg μ _)
      (fun _ => mul_nonneg (weight_nonneg μ _) (conditional_nonneg μ _ _))).trans (Real.sqrt_le_sqrt htv)
  have hsmall : ‖stateAt μ W - stateAt ν W‖ ≤ √η :=
    (amplitude_dist (fun _ => weight_nonneg μ _) (fun _ => weight_nonneg ν _)).trans
      (Real.sqrt_le_sqrt hV)
  calc
    _ ≤ ‖stateAt μ D - retainedLift hW q (stateAt μ W)‖ +
        ‖retainedLift hW q (stateAt μ W) - retainedLift hW q (stateAt ν W)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ √(2*√ξ) + √η := add_le_add hfull (by
      rw [retainedLift_dist hW q (conditional_nonneg μ)
        (fun z => conditional_total μ z (D \ W))]
      exact hsmall)
    _ = _ := add_comm _ _

theorem finite_step (μ ν : ProbabilityMeasure (α → Bool))
    (hY : Y ⊆ W) (hW : W ⊆ D) (hs : s ⊆ W)
    (T : Matrix (Pattern Y) (Pattern Y) ℂ) (f : Pattern s → ℝ)
    {B F η ξ : ℝ} (hB : 0 ≤ B) (hF : 0 ≤ F) (hT : ‖T‖ ≤ B) (hf : ∀ w, |f w| ≤ F)
    (hV : (∑ w : Pattern W, |weight μ w - weight ν w|) ≤ η)
    (hI : cmi (shannon μ) Y (W \ Y) (D \ W) ≤ ξ) :
    ‖Wave.onRegion (hY.trans hW) T (stateAt μ D) - read (hs.trans hW) f (stateAt μ D)‖ ≤
      ‖Wave.onRegion hY T (stateAt ν W) - read hs f (stateAt ν W)‖ +
        (B+F) * (√η + √(2*√ξ)) := by
  let q (z : Pattern (W \ Y)) (x : Pattern (D \ W)) := conditional μ z x
  let φ := retainedLift hW q (stateAt ν W)
  let ψ := stateAt μ D
  let T' := Wave.onRegion (hY.trans hW) T
  let g := read (hs.trans hW) f
  let e := √η + √(2*√ξ)
  let m := ‖Wave.onRegion hY T (stateAt ν W) - read hs f (stateAt ν W)‖
  have he : ‖ψ-φ‖ ≤ e := lift_error μ ν hY hW hV hI
  have hstep : ‖T' φ - g φ‖ = m := by
    change ‖Wave.onRegion (hY.trans hW) T (retainedLift hW q (stateAt ν W)) -
      read (hs.trans hW) f (retainedLift hW q (stateAt ν W))‖ = _
    rw [retainedLift_action hY hW q T,retainedLift_read hW hs q f,
      retainedLift_dist hW q (conditional_nonneg μ) (fun z => conditional_total μ z (D \ W))]
  have hop : ‖T' ψ-T' φ‖ ≤ B*e := by
    rw [← map_sub]
    refine (T'.le_opNorm _).trans ?_
    exact mul_le_mul ((Edge.norm_onRegion (hY.trans hW) T).trans_le hT) he (norm_nonneg _) hB
  have hread : ‖g φ-g ψ‖ ≤ F*e := by
    rw [norm_sub_rev]
    exact (read_dist _ f hF hf ψ φ).trans (mul_le_mul_of_nonneg_left he hF)
  change ‖T' ψ-g ψ‖ ≤ m + (B+F)*e
  calc
    _ ≤ ‖T' ψ-T' φ‖ + ‖T' φ-g ψ‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖T' ψ-T' φ‖ + (‖T' φ-g φ‖ + ‖g φ-g ψ‖) :=
      add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _)
    _ ≤ B*e + (m + F*e) := add_le_add hop (add_le_add hstep.le hread)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Transfer
end
