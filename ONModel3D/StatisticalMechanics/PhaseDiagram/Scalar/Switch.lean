module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Mask
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! On an open bond the two replica products must agree whenever
the summed weight is nonzero. Switching along a path then depends only
on the values at its endpoints. See scalar-phase/finite.md, lines 31–52. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open Filter
open scoped Topology

open MeasureTheory

variable {β : ℝ} {e : LatticeBond} {x y : Site} {S H : Finset LatticeBond}

def agreement (w : Double) (x : Site) : ℝ := (w.1 x).val 0 * (w.2 x).val 0

theorem agreement_sq (w : Double) (x : Site) : agreement w x * agreement w x = 1 := by
  rw [← sq,← sq_abs,agreement,abs_mul,Ising.abs_coordinate,Ising.abs_coordinate,one_mul,one_pow]

theorem source_eq (x y : Site) (w : Double) :
    pairSource x y w = agreement w x * agreement w y := by
  rw [pairSource,pair_apply,pair_apply,agreement,agreement]
  ring

theorem source_self (x : Site) (w : Double) : pairSource x x w = 1 :=
  (source_eq _ _ _).trans (agreement_sq _ _)

theorem entry_exchange (β : ℝ) (e : LatticeBond) (w : Double) :
    entry β e (1,0) w = pairSource e.1 (target e) w * entry β e (0,1) w := by
  have h : bondValue 1 e w.2 ^ 2 = 1 := by rw [← sq_abs,bond_abs,one_pow]
  rw [entry,entry,pairSource,pair_bond]
  norm_num [factor_apply,weight4]
  linear_combination -β * bondValue 1 e w.1 * Real.exp (-(β * bondValue 1 e w.1)) *
    Real.exp (-(β * bondValue 1 e w.2)) * h

theorem total_open (β : ℝ) (e : LatticeBond) (w : Double) :
    total β e (Finset.univ.erase (0,0)) w =
      1 - Real.exp (-(β * bondValue 1 e w.1)) * Real.exp (-(β * bondValue 1 e w.2)) := by
  have h : total β e Finset.univ w = 1 := by
    simp only [total,Fintype.sum_prod_type,entry,← Finset.mul_sum,factor_sum,mul_one]
  rw [total,Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  rw [total] at h
  rw [h]
  simp [entry,factor_apply,weight4]

theorem agree_of_open {w : Double}
    (h : total β e (Finset.univ.erase (0,0)) w ≠ 0) :
    agreement w e.1 = agreement w (target e) := by
  have he : bondValue 1 e w.1 = bondValue 1 e w.2 := by
    by_contra hn
    apply h
    rw [total_open,← Real.exp_add]
    rcases bond_sign e w.1 with hs|hs <;> rcases bond_sign e w.2 with ht|ht <;>
      simp_all only [mul_one,mul_neg_one,neg_neg,add_neg_cancel,neg_add_cancel,Real.exp_zero,
        sub_self,ne_eq,not_true_eq_false]
  have h1 : agreement w e.1 * agreement w (target e) = 1 := by
    rw [← source_eq,pairSource,pair_bond,he,← sq,← sq_abs,bond_abs,one_pow]
  calc
    _ = agreement w e.1 * (agreement w (target e) * agreement w (target e)) := by
      rw [agreement_sq,mul_one]
    _ = _ := by rw [← mul_assoc,h1,one_mul]

def background (β : ℝ) (S H : Finset LatticeBond) (w : Double) :=
  ∏ d ∈ S, total β d (row H d) w

theorem agreement_path {w : Double} (hs : H ⊆ S) (h : background β S H w ≠ 0)
    (hr : (graph (H : Set LatticeBond)).Reachable x y) : agreement w x = agreement w y := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => rfl
  | @tail u v _ huv ih =>
    obtain ⟨d,hd,hends⟩ := graph_adj.mp huv
    have ha := (Finset.prod_ne_zero_iff.mp h) d (hs hd)
    rw [row,ite_eq_left (show d ∈ H from hd)] at ha
    rcases hends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ih.trans (agree_of_open ha)
    · exact ih.trans (agree_of_open ha).symm

theorem mass_trace_pin (hb : 0 < β) (x y : Site) (he : e ∉ S) (hh : H ⊆ S) (a : Flag) :
    (joint hb x y).real (traceEdges S ⁻¹' {H} ∩ pin e a) =
      ∫ w, pairSource x y w * (entry β e a w * background β S H w) ∂stage β := by
  rw [trace_pin_eq he hh, mass_event]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  dsimp only
  rw [Finset.prod_insert he,ite_eq_left rfl,background]
  have ht (d : LatticeBond) (hd : d ∈ S) : (if d = e then {a} else row H d) = row H d :=
    ite_eq_right (ne_of_mem_of_not_mem hd he)
  rw [show total β e {a} w = entry β e a w by simp [total]]
  exact congrArg (_ * ·) (congrArg (_ * ·) (Finset.prod_congr rfl fun d hd => by rw [ht d hd]))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
end
