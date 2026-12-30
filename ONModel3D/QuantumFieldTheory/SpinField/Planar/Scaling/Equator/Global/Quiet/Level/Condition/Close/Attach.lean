module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Close.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Region.Branch
import Mathlib.Tactic.Ring

/-! Attach a remote wave depending on a collar record. This
isometry intertwines every operator on the inside region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Close

open MeasureTheory UniqueCFT.Entropy
open Equator.Prior.Square (shannon)
open Equator.Loop.Time.Light
open Strong (LatticeSpace)
open Strong.Region (stitch stitch_action)
open scoped InnerProductSpace

variable {ι : Type*} [DecidableEq ι] (ν : ProbabilityMeasure (ι → Bool)) {Z A B U : Finset ι}

def frame (Z A B : Finset ι) (v : LatticeSpace (Z ∪ A)) :
    Matrix (Pattern (Z ∪ A)) (Pattern B) ℂ :=
  Matrix.of fun p q =>
    v p * (Real.sqrt (weight (PinnedLaw ν
      (Wave.restrictBits (Finset.subset_union_left : Z ⊆ Z ∪ A) p)) q) : ℂ)

def attach (Z A B : Finset ι) (hb : Disjoint (Z ∪ A) B) (hu : Z ∪ A ∪ B = U) :
    LatticeSpace (Z ∪ A) →ₗᵢ[ℂ] LatticeSpace U where
  toFun v := stitch hb hu (Wave.embed (frame ν Z A B v))
  map_add' v w := by
    rw [← map_add]
    congr 1
    ext p
    exact add_mul _ _ _
  map_smul' c v := by
    rw [RingHom.id_apply,← map_smul]
    congr 1
    ext p
    exact mul_assoc _ _ _
  norm_map' v := by
    change ‖stitch hb hu (Wave.embed (frame ν Z A B v))‖ = ‖v‖
    rw [LinearIsometryEquiv.norm_map,← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    simp only [Wave.embed,WithLp.ofLp_toLp,Fintype.sum_prod_type,frame,Matrix.of_apply,
      norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (weight_nonneg _ _),
      ← Finset.mul_sum,sum_weight,mul_one]

variable (Z A B) (hb : Disjoint (Z ∪ A) B) (hu : Z ∪ A ∪ B = U)

theorem attach_entry (v : LatticeSpace (Z ∪ A)) (p : Pattern (Z ∪ A)) (q : Pattern B) :
    attach ν Z A B hb hu v ((split hb hu).symm (p,q)) = frame ν Z A B v p q := by
  change frame ν Z A B v ((split hb hu) ((split hb hu).symm (p,q))).1
    ((split hb hu) ((split hb hu).symm (p,q))).2 = _
  rw [Equiv.apply_symm_apply]

private theorem action (hz : Disjoint Z A) (v : LatticeSpace (Z ∪ A))
    (X : Matrix (Pattern A) (Pattern A) ℂ) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Pattern (Z ∪ A))).symm
        (Wave.onRegion Finset.subset_union_right X) * frame ν Z A B v =
      frame ν Z A B (Wave.onRegion Finset.subset_union_right X v) := by
  ext p q
  simp only [Wave.onRegion,StarAlgEquiv.symm_apply_apply,Matrix.mul_apply,frame,
    Matrix.of_apply,Matrix.ofLp_toEuclideanCLM,Matrix.mulVec,dotProduct,Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hp : Wave.rest A p = Wave.rest A x
  · have he : Wave.restrictBits (Finset.subset_union_left : Z ⊆ Z ∪ A) p =
        Wave.restrictBits Finset.subset_union_left x := by
      funext i
      exact congrFun hp ⟨i, Finset.mem_sdiff.mpr
        ⟨Finset.mem_union_left _ i.prop,Finset.disjoint_left.mp hz i.prop⟩⟩
    simp only [he,mul_assoc]
  · simp [hp]

theorem attach_action (hz : Disjoint Z A) (hs : A ⊆ U) (v : LatticeSpace (Z ∪ A))
    (X : Matrix (Pattern A) (Pattern A) ℂ) :
    Wave.onRegion hs X (attach ν Z A B hb hu v) =
      attach ν Z A B hb hu (Wave.onRegion Finset.subset_union_right X v) := by
  have ht : Z ∪ A ⊆ U := hu ▸ Finset.subset_union_left
  rw [← Edge.onRegion_trans (Finset.subset_union_right : A ⊆ Z ∪ A) ht]
  change Wave.onRegion ht _ (stitch hb hu (Wave.embed (frame ν Z A B v))) =
    stitch hb hu (Wave.embed _)
  rw [stitch_action,action ν Z A B hz]

theorem attach_cost (hz : Disjoint Z A) :
    ‖Wave.full ν U - attach ν Z A B hb hu (Wave.full ν (Z ∪ A))‖^2 ≤
      shannon ν (Z ∪ A) + shannon ν (Z ∪ B) - shannon ν U - shannon ν Z := by
  refine le_of_eq_of_le ?_ (conditional_cost ν hz hb hu)
  rw [EuclideanSpace.norm_sq_eq,← (split hb hu).symm.sum_comp,Fintype.sum_prod_type,
    ← (split hz rfl).symm.sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [cost,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [PiLp.sub_apply,attach_entry]
  let t := (split hz rfl).symm (z,x)
  have he : Wave.restrictBits (Finset.subset_union_left : Z ⊆ Z ∪ A) t = z :=
    congrArg Prod.fst ((split hz rfl).apply_symm_apply (z,x))
  change ‖(√(weight ν ((split hb hu).symm (t,y))) : ℂ) -
    (√(weight ν t) : ℂ) * (√(weight (PinnedLaw ν
      (Wave.restrictBits (Finset.subset_union_left : Z ⊆ Z ∪ A) t)) y) : ℂ)‖^2 = _
  rw [he,weight_split,Real.sqrt_mul (weight_nonneg ν t),Complex.ofReal_mul,
    ← mul_sub,norm_mul,mul_pow,← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,Real.sq_sqrt (weight_nonneg ν t)]
  unfold t
  rw [weight_split,← pinned_pinned,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Close
end
