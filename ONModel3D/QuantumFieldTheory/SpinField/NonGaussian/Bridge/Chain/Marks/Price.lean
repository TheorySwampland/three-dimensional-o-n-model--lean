module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks.Linear

/-! Marking a time leaves a word integral of the same kind. Each assigned set therefore commutes with ordinary unmarked chains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks

open MeasureTheory Filter Set
open scoped ENNReal Topology
variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J]
  {b c : Kernel I} {F H : Reading I} {q r u : I → ℝ} {v : J → I → ℝ≥0∞}
  {S T : Finset J} {k n j : ℕ}

def atSite (x : I) (b : Kernel I) : Kernel I
  | [] => 0
  | i::w => if i = x then visits x b w else 0

def attach (w : I → ℝ≥0∞) (b : Kernel I) : Kernel I :=
  fun u => ∑ i, w i * atSite i b u

def lag (w : I → ℝ≥0∞) (q r : I → ℝ) := ∑ i, w i * ENNReal.ofReal (q i-r i)
def price (v : J → I → ℝ≥0∞) (S : Finset J) (q r : I → ℝ) :=
  ∏ j ∈ S, lag (v j) q r

omit [DecidableEq I] in
theorem measurable_lag (w : I → ℝ≥0∞) (q : I → ℝ) : Measurable (lag w q) :=
  Finset.measurable_fun_sum _ fun _ _ =>
    (measurable_const.sub (measurable_pi_apply _)).ennreal_ofReal.const_mul _

omit [DecidableEq I] [DecidableEq J] in
theorem measurable_price (v : J → I → ℝ≥0∞) (S : Finset J) (q : I → ℝ) :
    Measurable (price v S q) := Finset.measurable_fun_prod _ fun _ _ => measurable_lag _ _

theorem atSite_eq (x : I) (b : Kernel I) (hf : Measurable F) :
    act (atSite x b) F = timed x b F := by
  rw [timed_eq x b hf]
  funext q
  rw [act,tsum_list,atSite,zero_mul,zero_add,Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
  · refine tsum_congr fun w => ?_
    rw [atSite,ite_eq_left rfl,integrate,integrate_primitive _ _ hf]
  exact fun i _ hi => by simp [atSite,hi]

theorem attach_eq (w : I → ℝ≥0∞) (b : Kernel I) (hf : Measurable F) (q : I → ℝ) :
    act (attach w b) F q = act b (fun r => lag w q r * F r) q := by
  have hm (i : I) : Measurable (fun r => w i * spend i (q i) F r) :=
    (measurable_spend _ _ hf).const_mul _
  have hh (r : I → ℝ) : lag w q r * F r = ∑ i, w i * spend i (q i) F r := by
    simp only [lag,spend,Finset.sum_mul,mul_assoc]
  conv_rhs =>
    simp only [hh]
    rw [act_sum _ _ (fun i _ => hm i)]
  simp only [act_scale _ (measurable_spend _ _ hf)]
  conv_lhs =>
    simp only [act,attach,Finset.sum_mul,mul_assoc]
    rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.tsum_mul_left]
  exact congrArg (fun K : Reading I => w i * K q) (atSite_eq i b hf)

def assigned (v : J → I → ℝ≥0∞) (S : Finset J) (b : Kernel I) : Kernel I :=
  S.toList.foldr (fun j => attach (v j)) b

omit [DecidableEq J] in
theorem assigned_eq (v : J → I → ℝ≥0∞) (S : Finset J) (b : Kernel I)
    (hf : Measurable F) (q : I → ℝ) :
    act (assigned v S b) F q = act b (fun r => price v S q r * F r) q := by
  have he (l : List J) (H : Reading I) (hh : Measurable H) :
      act (l.foldr (fun j => attach (v j)) b) H q =
        act b (fun r => (l.map (fun j => lag (v j) q r)).prod * H r) q := by
    induction l generalizing H with
    | nil => simp
    | cons j l ih =>
      rw [List.foldr_cons,attach_eq _ _ hh,ih (fun r => lag (v j) q r * H r) ((measurable_lag _ _).mul hh)]
      simp only [List.map_cons,List.prod_cons,mul_assoc,mul_left_comm]
  rw [assigned,he _ _ hf]
  simp only [Finset.prod_map_toList,price]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks
end
