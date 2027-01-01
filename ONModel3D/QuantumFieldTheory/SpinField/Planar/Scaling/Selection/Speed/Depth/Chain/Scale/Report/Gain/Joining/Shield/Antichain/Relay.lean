module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Private

/-! Evaluate later rows at a prescribed vector of first letters. The
sum over histories equals elimination of just the later rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory Reference
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

namespace Physical.TreeLaw

attribute [local instance 2000] indexDecidable stopDecidable

variable {B Ω : Type} {m : ℕ} {L : Experiment.Layout m}
    {A : Finset L.Index}

variable [Fintype B]

def relay (K : Rules B m) (f : (↥L.nodes → B) → ℝ) (x : ↥L.leaf → B) :=
  ∑ z : ↥L.nodes → B, if cohort z = x then (∏ i, laterWeight K z i) * f z else 0

open Precision (marked)

theorem collect (p : ↥L.leaf → Law (Word B m)) (W : ↥L.leaf → Word B m → ℝ)
    (H : Word B m → Law B) (K : Rules B m) (f : (↥L.nodes → B) → ℝ) :
    (∑ z, occupy p W H K z * f z) =
      ∑ x, (∏ i, marked p W (fun _ => H) i (x i)) * relay K f x := by
  simp only [relay,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  simp only [occupy,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true,mul_assoc]

def above (L : Experiment.Layout m) := univ.filter fun i : ↥L.nodes => i.val.1 ≠ 0

variable [Nonempty B]

def fill (x : ↥L.leaf → B) : ↥L.nodes → B
  | ⟨(0,y),h⟩ => x ⟨y,(L.base _).mp h⟩
  | ⟨(_+1,_),_⟩ => Classical.ofNonempty

theorem fixed_mass (q : Law B) (K : Rules B m) (x : ↥L.leaf → B) (z : ↥L.nodes → B) :
    (∏ i, (chain q K L).slot () (fill x) (above L) z i) =
      if cohort z = x then ∏ i, laterWeight K z i else 0 := by
  split
  next he =>
    have h (y : ↥L.leaf) : z (first L y) = x y := congrFun he y
    refine prod_congr rfl ?_
    rintro ⟨⟨_|j,v⟩,hv⟩ _
    · have hh : z ⟨(0,v),hv⟩ = x ⟨v,(L.base _).mp hv⟩ := h ⟨v,(L.base _).mp hv⟩
      simp [Ordered.slot,above,fill,laterWeight,hh]
    simp [Ordered.slot,above,chain,node,laterWeight]
  next he =>
    obtain ⟨y,hy⟩ := Function.ne_iff.mp he
    refine prod_eq_zero (mem_univ (first L y)) ?_
    change z (first L y) ≠ x y at hy
    simp [Ordered.slot,above,first,fill] at hy ⊢
    exact hy

private theorem univ_eq {Y : Type} {i j : Fintype Y} : @univ Y i = @univ Y j :=
  congrArg (@univ Y) (Subsingleton.elim i j)

theorem relay_eq (q : Law B) (K : Rules B m) (f : (↥L.nodes → B) → ℝ)
    (x : ↥L.leaf → B) :
    relay K f x = (chain q K L).eval () (fill x) (above L) f := by
  simp only [Ordered.eval,fixed_mass,ite_mul,zero_mul,relay]
  exact sum_congr univ_eq (fun _ _ => rfl)

theorem relay_one (q : Law B) (K : Rules B m) (x : ↥L.leaf → B) :
    relay K (fun _ : ↥L.nodes → B => 1) x = 1 := by
  rw [relay_eq q,Ordered.eval_one]

end Physical.TreeLaw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
