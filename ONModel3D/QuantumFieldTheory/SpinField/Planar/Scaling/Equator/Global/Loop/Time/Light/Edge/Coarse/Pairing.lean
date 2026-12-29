module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Coarse.Coordinate

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge.Coarse

open Matrix MeasureTheory UniqueCFT.Entropy
open Equator.Plane (Bit data sample)
open Equator.Plane.Bridge (Row)
open scoped InnerProductSpace

variable {s t : Finset Bit} {p : Index}

abbrev join (hd : Disjoint s t) (a : Row s) (z : Row t) : Row (s ∪ t) :=
  (split hd rfl).symm (a,z)

private theorem sample_coord {s : Finset Bit} (h : s ⊆ Patch.total p)
    (a : Row s) (x : Row (Patch.total p)) :
    (Plane.sampleAtom p a).ofLp x = if Wave.restrictBits h x = a then Wave.state.val p x else 0 := by
  rw [Plane.sampleAtom,dite_eq_left h]

private theorem wave_coord (x : Row (Patch.total p)) :
    Wave.state.val p x = (Real.sqrt (UniqueCFT.Entropy.weight (data (sample p.2.1)) x) : ℂ) := rfl

private theorem join_restrict_left (hd : Disjoint s t) (a : Row s) (z : Row t) :
    Wave.restrictBits Finset.subset_union_left (join hd a z) = a :=
  congrArg Prod.fst ((split hd rfl).apply_symm_apply (a,z))

private theorem join_restrict_right (hd : Disjoint s t) (a : Row s) (z : Row t) :
    Wave.restrictBits Finset.subset_union_right (join hd a z) = z :=
  congrArg Prod.snd ((split hd rfl).apply_symm_apply (a,z))

private theorem split_restrict {u v : Finset Bit} (h : u ⊆ v) (x : Row u) (r : Row (v \ u)) :
    Wave.restrictBits h ((split disjoint_sdiff_self_right (Finset.union_sdiff_of_subset h)).symm (x,r)) = x :=
  congrArg Prod.fst ((split disjoint_sdiff_self_right (Finset.union_sdiff_of_subset h)).apply_symm_apply (x,r))

private theorem split_rest {u v : Finset Bit} (h : u ⊆ v) (x : Row u) (r : Row (v \ u)) :
    Wave.rest u ((split disjoint_sdiff_self_right (Finset.union_sdiff_of_subset h)).symm (x,r)) = r :=
  congrArg Prod.snd ((split disjoint_sdiff_self_right (Finset.union_sdiff_of_subset h)).apply_symm_apply (x,r))

/-- A matrix unit sends precisely the incoming digit row into its outgoing
row, with its full exterior coordinates kept in the wave vector. -/
theorem single_norm_sq (h : s ⊆ Patch.total p) (a b : Row s) :
    ‖Wave.onRegion h (Matrix.single a b 1) (Wave.state.val p)‖ ^ 2 =
      UniqueCFT.Entropy.weight (data (sample p.2.1)) b := by
  let μ := data (sample p.2.1)
  let e := split disjoint_sdiff_self_right (Finset.union_sdiff_of_subset h)
  rw [EuclideanSpace.norm_sq_eq,← Equiv.sum_comp e.symm,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · calc
      _ = ∑ r : Row (Patch.total p \ s), μ.toMeasure.real (cylinder b ∩ cylinder r) := by
        apply Finset.sum_congr rfl
        intro r _
        rw [single_coord,split_restrict h,ite_eq_left rfl]
        have hr : replace h b (e.symm (a,r)) = e.symm (b,r) :=
          (replace_unique h (split_restrict h b r) ((split_rest h b r).trans (split_rest h a r).symm)).symm
        rw [hr,wave_coord,Complex.norm_real,Real.norm_eq_abs,sq_abs,
          Real.sq_sqrt (weight_nonneg μ _),UniqueCFT.Entropy.weight,cylinder_split_symm]
      _ = _ := sum_inter_cylinder μ _ (measurableSet_cylinder b)
  · intro x _ hxa
    apply Finset.sum_eq_zero
    intro r _
    rw [single_coord,show Wave.restrictBits h (e.symm (x,r)) = x from split_restrict h x r,
      ite_eq_right hxa,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  · simp

/-- Testing a matrix unit against an outgoing cylinder records the
off-diagonal entry with the same finite exterior label on both sides. -/
theorem single_inner (hd : Disjoint s t) (h : s ∪ t ⊆ Patch.total p) (a b : Row s) (z : Row t) :
    ⟪Plane.sampleAtom p (join hd a z),
      Wave.onRegion (Finset.subset_union_left.trans h) (Matrix.single a b 1) (Wave.state.val p)⟫_ℂ =
      (reduction (data (sample p.2.1)) (s ∪ t) (Patch.total p \ (s ∪ t))
        (join hd a z) (join hd b z) : ℂ) := by
  let μ := data (sample p.2.1)
  let e := split disjoint_sdiff_self_right (Finset.union_sdiff_of_subset h)
  let hs : s ⊆ Patch.total p := Finset.subset_union_left.trans h
  let ht : t ⊆ Patch.total p := Finset.subset_union_right.trans h
  rw [PiLp.inner_apply,← Equiv.sum_comp e.symm,Fintype.sum_prod_type,reduction_apply]
  rw [Finset.sum_eq_single (join hd a z),Complex.ofReal_sum]
  · apply Finset.sum_congr rfl
    intro r _
    let q := e.symm (join hd a z,r)
    let q' := e.symm (join hd b z,r)
    have hqa : Wave.restrictBits hs q = a := by
      change Wave.restrictBits Finset.subset_union_left (Wave.restrictBits h q) = a
      rw [split_restrict h]
      exact join_restrict_left hd a z
    have hqb : Wave.restrictBits hs q' = b := by
      change Wave.restrictBits Finset.subset_union_left (Wave.restrictBits h q') = b
      rw [split_restrict h]
      exact join_restrict_left hd b z
    have hqz (x : Row s) : Wave.restrictBits ht (e.symm (join hd x z,r)) = z := by
      change Wave.restrictBits Finset.subset_union_right
        (Wave.restrictBits h (e.symm (join hd x z,r))) = z
      rw [split_restrict h]
      exact join_restrict_right hd x z
    have hab : Wave.rest s q' = Wave.rest s q :=
      (Wave.rest_iff hd ht rfl q' q).mpr
        ⟨(hqz b).trans (hqz a).symm,
          (split_rest h _ r).trans (split_rest h _ r).symm⟩
    have hrep : replace hs b q = q' := (replace_unique hs hqb hab).symm
    change inner ℂ ((Plane.sampleAtom p (join hd a z)).ofLp q)
      ((Wave.onRegion hs (Matrix.single a b 1) (Wave.state.val p)).ofLp q) = _
    rw [sample_coord h,split_restrict h,ite_eq_left rfl,single_coord,hqa,ite_eq_left rfl,hrep,
      wave_coord,wave_coord,RCLike.inner_apply,Complex.conj_ofReal,← Complex.ofReal_mul,mul_comm]
    simp only [UniqueCFT.Entropy.weight,q,q',e,cylinder_split_symm]
  · intro x _ hxa
    apply Finset.sum_eq_zero
    intro r _
    rw [sample_coord h,show Wave.restrictBits h (e.symm (x,r)) = x from split_restrict h x r,
      ite_eq_right hxa,inner_zero_left]
  · simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge.Coarse
end
