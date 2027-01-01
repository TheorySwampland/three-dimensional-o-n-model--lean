module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Reading

/-! Regroup a finite set of seam indices without changing the total or root reading. Distinct indices may be sent to the same physical label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch

open Finset
open Letter.Period.Magnetic.Insertion.Tree (Branch Wall Reading)
open scoped Classical

variable {ι κ E J : Type} [CommRing E] [CommRing J]
    (s : Finset ι) (f : ι → κ)

def gather : Letter.Period.Magnetic.Insertion.Tree.Branch E ι →* Letter.Period.Magnetic.Insertion.Tree.Branch E κ where
  toFun x :=
    ⟨x.base,x.total,x.missing,x.closed,
      fun j => ∑ i ∈ s.filter (fun i => f i = j), x.first i,
      fun j => ∑ i ∈ s.filter (fun i => f i = j), x.second i⟩
  map_one' := by
    refine Branch.ext rfl rfl rfl rfl ?_ ?_
    · funext j
      exact sum_const_zero
    funext j
    exact sum_const_zero
  map_mul' x y := by
    refine Branch.ext rfl rfl rfl rfl ?_ ?_
    · funext j
      change (∑ i ∈ s.filter (fun i => f i = j), (x.first i*y.base+x.base*y.first i)) =
        (∑ i ∈ s.filter (fun i => f i = j), x.first i)*y.base +
          x.base*(∑ i ∈ s.filter (fun i => f i = j), y.first i)
      rw [sum_add_distrib,sum_mul,mul_sum]
    funext j
    change (∑ i ∈ s.filter (fun i => f i = j), (x.second i*y.base+x.base*y.second i)) =
      (∑ i ∈ s.filter (fun i => f i = j), x.second i)*y.base +
        x.base*(∑ i ∈ s.filter (fun i => f i = j), y.second i)
    rw [sum_add_distrib,sum_mul,mul_sum]

theorem gather_leaf (e : E) : gather s f (Branch.leaf e) = Branch.leaf e := by
  refine Branch.ext rfl rfl rfl rfl ?_ ?_ <;> funext j <;> exact sum_const_zero

theorem gather_base (x : Branch E ι) : (gather s f x).base = x.base := rfl

theorem gather_first (x : Branch E ι) (j : κ) :
    (gather s f x).first j = ∑ i ∈ s.filter (fun i => f i = j), x.first i := rfl

theorem gather_second (x : Branch E ι) (j : κ) :
    (gather s f x).second j = ∑ i ∈ s.filter (fun i => f i = j), x.second i := rfl

theorem gather_pass (w : Wall E) (k : Bool) {i : ι} (hi : i ∈ s) (x : Letter.Period.Magnetic.Insertion.Tree.Branch E ι) :
    gather s f (w.pass k i x) = w.pass k (f i) (gather s f x) := by
  have hv (j : κ) (t : E) :
      (∑ a ∈ s.filter (fun a => f a = j), if a = i then t else 0) =
        if j = f i then t else 0 := by
    rw [sum_ite_eq']
    simp only [mem_filter,hi,true_and,show f i = j ↔ j = f i from eq_comm]
  refine Branch.ext rfl rfl rfl rfl ?_ ?_ <;> funext j <;> cases k <;>
    simp only [gather_first,gather_second,gather_base,Wall.pass,Wall.across,Wall.carry,
      Bool.false_eq_true,ite_false,ite_true,sum_add_distrib,hv,map_sum,add_zero]

theorem gather_root (R : Reading E J) (x : Letter.Period.Magnetic.Insertion.Tree.Branch E ι) :
    R.root (gather s f x) = R.root x := rfl

theorem gather_total (R : Reading E J) (x : Letter.Period.Magnetic.Insertion.Tree.Branch E ι) :
    R.total (gather s f x) = R.total x := rfl

theorem gather_edge (R : Reading E J) (x : Letter.Period.Magnetic.Insertion.Tree.Branch E ι) (j : κ) :
    R.edge (gather s f x) j = ∑ i ∈ s.filter (fun i => f i = j), R.edge x i := by
  change R.variation (∑ i ∈ s.filter (fun i => f i = j), x.first i) +
    R.value (∑ i ∈ s.filter (fun i => f i = j), x.second i) = _
  simp only [map_sum,Reading.edge,sum_add_distrib]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch
end
