module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Power
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Path
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Holding

/-! Locality and linearity of the labelled word integral on the entire interval of admissible remaining radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks

open MeasureTheory Filter Set
open scoped ENNReal Topology
variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J]
  {b c : Kernel I} {F H : Reading I} {q r u : I → ℝ} {v : J → I → ℝ≥0∞}
  {S T : Finset J} {k n j : ℕ}

omit [Fintype I] in
theorem below (b : Kernel I) (hq : 0 ≤ q) (hh : ∀ r, 0 ≤ r → r ≤ q → F r ≤ H r) :
    act b F q ≤ act b H q := by
  suffices hv : ∀ w u, 0 ≤ u → u ≤ q → integrate w F u ≤ integrate w H u from
    tsum_le_tsum fun w => mul_le_mul_right (hv w q hq le_rfl) _
  intro w
  induction w with
  | nil => exact hh
  | cons x w ih =>
    intro u hu hq
    simp only [integrate,primitive]
    refine setLIntegral_mono' measurableSet_Ioo fun t ht => ih _ (Sector.update_nonneg hu x ht.1.le) ?_
    exact (record_le (h := initial u) (a := x) ht.2.le).trans hq

omit [Fintype I] in
theorem congr (b : Kernel I) (hq : 0 ≤ q) (hh : ∀ r, 0 ≤ r → r ≤ q → F r = H r) :
    act b F q = act b H q :=
  le_antisymm (below b hq fun r hr hu => (hh r hr hu).le)
    (below b hq fun r hr hu => (hh r hr hu).ge)

omit [Fintype I] in
theorem iterate_below (b : Kernel I) (k : ℕ) (hq : 0 ≤ q)
    (hh : ∀ r, 0 ≤ r → r ≤ q → F r ≤ H r) :
    iterate b k F q ≤ iterate b k H q := by
  induction k generalizing q with
  | zero => exact hh _ hq le_rfl
  | succ k ih => exact below b hq fun _ hr hu => ih hr fun s hs hl => hh s hs (hl.trans hu)

omit [Fintype I] in
theorem iterate_congr (b : Kernel I) (k : ℕ) (hq : 0 ≤ q)
    (hh : ∀ r, 0 ≤ r → r ≤ q → F r = H r) :
    iterate b k F q = iterate b k H q :=
  le_antisymm (iterate_below b k hq fun r hr hu => (hh r hr hu).le)
    (iterate_below b k hq fun r hr hu => (hh r hr hu).ge)

omit [Fintype I] in
theorem act_zero (b : Kernel I) (q : I → ℝ) : act b (fun _ => 0) q = 0 := by
  simpa using act_scale b (F := fun _ => 1) measurable_const 0 q

omit [Fintype I] in
theorem act_sum {α : Type*} (b : Kernel I) (U : Finset α) {f : α → Reading I}
    (hm : ∀ i ∈ U, Measurable (f i)) (q : I → ℝ) :
    act b (fun r => ∑ i ∈ U, f i r) q = ∑ i ∈ U, act b (f i) q := by
  classical
  induction U using Finset.induction_on with
  | empty => simpa using act_zero b q
  | @insert x U hx ih =>
    simp only [Finset.sum_insert hx,act_add _ (hm _ (Finset.mem_insert_self ..))]
    rw [ih fun i hi => hm i (Finset.mem_insert_of_mem hi)]

theorem iterate_sum {α : Type*} (b : Kernel I) (k : ℕ) (U : Finset α) {f : α → Reading I}
    (hm : ∀ i ∈ U, Measurable (f i)) (q : I → ℝ) :
    iterate b k (fun r => ∑ i ∈ U, f i r) q = ∑ i ∈ U, iterate b k (f i) q := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    rw [iterate,funext ih]
    exact act_sum b _ (f := fun i => iterate b k (f i)) (fun i hi => measurable_iterate b (hm i hi) k) q

theorem iterate_scale (b : Kernel I) (k : ℕ) (hf : Measurable F) (c : ℝ≥0∞) (q : I → ℝ) :
    iterate b k (fun r => c * F r) q = c * iterate b k F q := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    rw [iterate,funext ih,act_scale _ (measurable_iterate _ hf _)]
    rfl

theorem iterate_swap (b c : Kernel I) (k : ℕ) (hf : Measurable F) :
    act c (iterate b k F) = iterate b k (act c F) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate,act_comm c b (measurable_iterate _ hf _),ih];rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks
end
