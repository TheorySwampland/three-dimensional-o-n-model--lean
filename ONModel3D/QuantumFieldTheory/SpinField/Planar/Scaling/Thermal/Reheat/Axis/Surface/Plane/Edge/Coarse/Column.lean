module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Coarse.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Coarse.Column
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Coarse.Pairing

/-! Matrix units on a fixed finite digit set, with the exterior
amplitudes of the actual temperature row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Coarse

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane (Bit data block layer block_mono)
open Equator.Plane.Bridge (Config Row hit)
open Length (Band)
open NonGaussian (betaChi)
open UniqueCFT.Entropy
open scoped Topology InnerProductSpace

open Light.Edge.Coarse (act act_of_subset volume_limit act_bound cell coefficient join)

open Matrix
open Light.Edge (regionHom_apply)
open Light.Edge.Coarse (single_coord replace replace_unique replace_restrict
  join_restrict_left join_restrict_right split_restrict split_rest)

variable (β : Band) {s t : Finset Bit} {p : Index}

def sampleVector (β : Band) (p : Index) : Wave.Layer p :=
  Wave.full (data (sample β p.2.1)) (Patch.total p)

private theorem sample_coord {s : Finset Bit} (h : s ⊆ Patch.total p)
    (a : Row s) (x : Row (Patch.total p)) :
    (sampleAtom β p a).ofLp x = if Wave.restrictBits h x = a then sampleVector β p x else 0 := by
  rw [sampleAtom,dite_eq_left h]
  rfl

private theorem wave_coord (x : Row (Patch.total p)) :
    sampleVector β p x = (Real.sqrt (UniqueCFT.Entropy.weight (data (sample β p.2.1)) x) : ℂ) := rfl

/-- A matrix unit sends precisely the incoming digit row into its outgoing
row, with its full exterior coordinates kept in the wave vector. -/
theorem single_norm_sq (h : s ⊆ Patch.total p) (a b : Row s) :
    ‖Wave.onRegion h (Matrix.single a b 1) (sampleVector β p)‖ ^ 2 =
      UniqueCFT.Entropy.weight (data (sample β p.2.1)) b := by
  let μ := data (sample β p.2.1)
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
    ⟪sampleAtom β p (join hd a z),
      Wave.onRegion (Finset.subset_union_left.trans h) (Matrix.single a b 1) (sampleVector β p)⟫_ℂ =
      (reduction (data (sample β p.2.1)) (s ∪ t) (Patch.total p \ (s ∪ t))
        (join hd a z) (join hd b z) : ℂ) := by
  let μ := data (sample β p.2.1)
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
    change inner ℂ ((sampleAtom β p (join hd a z)).ofLp q)
      ((Wave.onRegion hs (Matrix.single a b 1) (sampleVector β p)).ofLp q) = _
    rw [sample_coord β h,split_restrict h,ite_eq_left rfl,single_coord,hqa,ite_eq_left rfl,hrep,
      wave_coord,wave_coord,RCLike.inner_apply,Complex.conj_ofReal,← Complex.ofReal_mul,mul_comm]
    simp only [UniqueCFT.Entropy.weight,q,q',e,cylinder_split_symm]
  · intro x _ hxa
    apply Finset.sum_eq_zero
    intro r _
    rw [sample_coord β h,show Wave.restrictBits h (e.symm (x,r)) = x from split_restrict h x r,
      ite_eq_right hxa,inner_zero_left]
  · simp
private theorem unit_sample (h : s ⊆ Patch.total p) (a b c : Row s) :
    Wave.onRegion h (Matrix.single a b 1) (sampleAtom β p c) =
      if b = c then Wave.onRegion h (Matrix.single a b 1) (sampleVector β p) else 0 := by
  by_cases hbc : b = c
  · rw [ite_eq_left hbc]
    ext q
    change (Wave.onRegion h (Matrix.single a b 1) (sampleAtom β p c)).ofLp q = _
    rw [single_coord,single_coord,sample_coord β h,replace_restrict,ite_eq_left hbc]
  rw [ite_eq_right hbc]
  ext q
  change (Wave.onRegion h (Matrix.single a b 1) (sampleAtom β p c)).ofLp q = 0
  rw [single_coord,sample_coord β h,replace_restrict,ite_eq_right hbc,ite_self]

/-- The action on a fixed input cylinder uses the corresponding matrix column. -/
theorem column (h : s ⊆ Patch.total p) (M : Matrix (Row s) (Row s) ℂ) (b : Row s) :
    Wave.onRegion h M (sampleAtom β p b) =
      ∑ a : Row s, M a b • Wave.onRegion h (Matrix.single a b 1) (sampleVector β p) := by
  have hM : M = ∑ x : Row s, ∑ y : Row s, M x y • Matrix.single x y 1 := by
    ext i j
    simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.single_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro y _ hy
        simp [hy]
      · simp
    · intro x _ hx
      simp [hx]
    · simp
  rw [← regionHom_apply]
  nth_rw 1 [hM]
  simp only [map_sum,map_smul,sum_apply,smul_apply,
    regionHom_apply,unit_sample β]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single b]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Coarse
end
