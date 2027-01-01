module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Grade.Span


/-! Retain a matched representative only through the required order. The test is compatible with multiplication, finite sums and positive-order substitution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Grade

open Finset PowerSeries WordJet
open scoped Classical

variable {n i j : ℕ} {x y : Pair}

def agrees (n : ℕ) (x y : Pair) :=
  ∀ i ≤ n, coeff i x.1 = coeff i y.1 ∧ ∀ t, coeff i (x.2 t) = coeff i (y.2 t)

def linked (n : ℕ) (x : Pair) := ∃ y ∈ span n, agrees n x y

theorem link (h : x ∈ span n) : linked n x :=
  ⟨x,h,fun _ _ => ⟨rfl,fun _ => rfl⟩⟩

theorem linked.congr (h : linked n x) (he : agrees n x y) : linked n y := by
  obtain ⟨z,hz,hh⟩ := h
  exact ⟨z,hz,fun i hi => ⟨(he i hi).1.symm.trans (hh i hi).1,fun t =>
    ((he i hi).2 t).symm.trans ((hh i hi).2 t)⟩⟩

theorem linked.add (h : linked n x) (g : linked n y) : linked n (x+y) := by
  obtain ⟨z,hz,hh⟩ := h
  obtain ⟨w,hw,hg⟩ := g
  refine ⟨_,(span n).add_mem hz hw,fun i hi => ?_⟩
  simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add,(hh i hi).1,(hg i hi).1,
    (hh i hi).2,(hg i hi).2,and_self,implies_true]

theorem linked.sub (h : linked n x) (g : linked n y) : linked n (x-y) := by
  obtain ⟨z,hz,hh⟩ := h
  obtain ⟨w,hw,hg⟩ := g
  refine ⟨_,(span n).sub_mem hz hw,fun i hi => ?_⟩
  simp only [Prod.fst_sub,Prod.snd_sub,Pi.sub_apply,map_sub,(hh i hi).1,(hg i hi).1,
    (hh i hi).2,(hg i hi).2,and_self,implies_true]

theorem linked.smul (h : linked n x) (c : ℝ) : linked n (c • x) := by
  obtain ⟨z,hz,hh⟩ := h
  refine ⟨_,(span n).smul_mem c hz,fun i hi => ?_⟩
  simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,map_smul,(hh i hi).1,
    (hh i hi).2,and_self,implies_true]

theorem agree_product {a b c d : Direction}
    (ha : ∀ i ≤ n, coeff i a = coeff i c) (hb : ∀ i ≤ n, coeff i b = coeff i d) (hj : j ≤ n) :
    coeff j (a*b) = coeff j (c*d) := by
  rw [coeff_mul,coeff_mul]
  refine sum_congr rfl fun z hz => ?_
  have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hz
  rw [ha z.1 (by omega),hb z.2 (by omega)]

theorem linked.mul (h : linked n x) (g : linked n y) : linked n (x*y) := by
  obtain ⟨z,hz,hh⟩ := h
  obtain ⟨w,hw,hg⟩ := g
  refine ⟨_,Grade.mul hz hw,fun i hi => ⟨?_,fun t => ?_⟩⟩
  · exact agree_product (fun j hj => (hh j hj).1) (fun j hj => (hg j hj).1) hi
  exact agree_product (fun j hj => (hh j hj).2 t) (fun j hj => (hg j hj).2 t) hi

theorem linked.pow (h : linked n x) (k : ℕ) : linked n (x^k) := by
  induction k with
  | zero => rw [pow_zero]; exact link (one _)
  | succ k ih => rw [pow_succ]; exact ih.mul h

theorem linked.sum {I : Type} {s : Finset I} {f : I → Pair}
    (h : ∀ i ∈ s, linked n (f i)) : linked n (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact link (span n).zero_mem
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Grade
end
