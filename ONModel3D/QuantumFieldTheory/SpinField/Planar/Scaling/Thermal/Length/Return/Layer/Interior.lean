module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer

/-! Extend the magnetic weights from the support of a layer to the
whole lattice in the current free row. Nonnegativity of the edges is
independent of criticality. -/

public section
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return (Active)

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer

open NonGaussian
open Free (Dose edge)

variable {ν : State} {r : Dose} {a b : Site → ℝ} {U c : ℝ} {i j : Site}

private theorem term_nonneg_active (hν : Active ν)
    (hb : ∀ i, 0 < b i) (i j : Site) : 0 ≤ 4 * edge ν i j / b j :=
  div_nonneg (mul_nonneg (by norm_num) (hν.twoPoint_nonneg _)) (hb j).le

theorem le_extend_active (hν : Active ν) (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 < b i) (hU : 0 ≤ U) (i : Site) : a i ≤ extend ν r a b U i := by
  rw [extend]
  split
  · exact le_rfl
  refine (le_mul_of_one_le_left (ha i).le (growth_one_le hU)).trans
    (mul_le_mul_of_nonneg_left ?_ (growth_pos hU).le)
  split
  · exact le_rfl
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => term_nonneg_active hν hb i j)

theorem extend_pos_active (hν : Active ν) (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 < b i) (hU : 0 ≤ U) (i : Site) : 0 < extend ν r a b U i :=
  (ha i).trans_le (le_extend_active hν ha hb hU i)

/-- One edge entering the active region is bounded by the extended
unit. The correction sum is needed only when the bare separation fails. -/
theorem extend_edge_active (hν : Active ν) (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 < b i) (hU : 0 ≤ U) (hi : r i = 0) (hj : r j ≠ 0) :
    4 * growth U * edge ν i j ≤ extend ν r a b U i * b j := by
  rw [extend,ite_eq_right (not_not.mpr hi),mul_comm (4:ℝ) (growth U),mul_assoc,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (growth_pos hU).le
  split
  · rename_i h
    exact (le_div_iff₀' (by norm_num : (0:ℝ) < 4)).mp (h.2 j hj)
  · rw [← div_le_iff₀ (hb j)]
    exact (Finset.single_le_sum (fun k _ => term_nonneg_active hν hb i k)
      (Finsupp.mem_support_iff.mpr hj)).trans (le_add_of_nonneg_left (ha i).le)

/-- Only containment of the test support in the active set is used.
The mass bound is still computed with the original two units. -/
theorem extend_row_active (hν : Active ν) (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 < b i) (hU : 0 ≤ U) {q : Dose} (hq : 0 ≤ q)
    (hs : ∀ j, q j ≠ 0 → r j ≠ 0) (ht : ∑ j ∈ q.support, q j * a j * b j ≤ c)
    (hi : r i = 0) :
    (4 * growth U) * (∑ j ∈ q.support, edge ν i j * q j * extend ν r a b U j) ≤
      c * extend ν r a b U i := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (extend_pos_active hν ha hb hU i).le)
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have h₁ := hs j (Finsupp.mem_support_iff.mp hj)
  rw [extend_active h₁]
  have h₂ := mul_le_mul_of_nonneg_right (extend_edge_active hν ha hb hU hi h₁)
    (mul_nonneg (hq j) (ha j).le)
  linarith only [h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer

open NonGaussian
open Free (edge Dose)

variable {ν : State} {a b : Site → ℝ} {U : ℝ}

private theorem extend_rows_active (hν : Active ν)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hU : 0 ≤ U)
    {r q : Dose} (hq : 0 ≤ q) (hs : ∀ j, q j ≠ 0 → r j ≠ 0)
    {D c : ℝ} (ht : ∑ j ∈ q.support, q j * a j * b j ≤ D)
    (hc : D ≤ 4 * growth U * c)
    (hr : ∀ i, r i ≠ 0 → ∑ x ∈ q.support, edge ν i x * q x * a x ≤ c * a i) :
    Free.row ν q (extend ν r a b U) c := by
  intro i
  by_cases hi : r i = 0
  · have hg := growth_pos hU
    apply le_of_mul_le_mul_left _ (show 0 < 4 * growth U by positivity)
    refine (extend_row_active hν ha hb hU hq hs ht hi).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc (extend_pos_active hν ha hb hU i).le
  rw [extend_active hi]
  exact (le_of_eq (Finset.sum_congr rfl fun x hx => by
    rw [extend_active (hs x (Finsupp.mem_support_iff.mp hx))])).trans (hr i hi)

variable {K : Type} [Fintype K] {f : K → Dose} {u : K → ℝ}

theorem Interior.scale_active (h : Interior ν f a b u) (hν : Active ν)
    (hU : ∑ j, u j ≤ U) :
    Free.Scale ν (Layer.total f Finset.univ) (extend ν (Layer.total f Finset.univ) a b U)
      (extend ν (Layer.total f Finset.univ) b a U) := by
  have hu : 0 ≤ U := (Finset.sum_nonneg fun j _ => h.nonneg j).trans hU
  have hc : U ≤ 4 * growth U * (1/2) := by unfold growth; linarith only [hu]
  have hr := total_nonneg h.pos Finset.univ
  refine ⟨extend_pos_active hν h.ha h.hb hu, extend_pos_active hν h.hb h.ha hu,
    extend_rows_active hν h.ha h.hb hu hr (fun _ => id) (h.total_le hU) hc
      (fun i hi => h.rows i hi a (by simp)), ?_⟩
  refine extend_rows_active hν h.hb h.ha hu hr (fun _ => id) ?_ hc
    (fun i hi => h.rows i hi b (by simp))
  exact (le_of_eq (Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _)).trans (h.total_le hU)

theorem Interior.cost_active (h : Interior ν f a b u) (hν : Active ν)
    (hu : 0 ≤ U) (j : K) :
    Free.Cost ν (f j) (extend ν (Layer.total f Finset.univ) a b U)
      (extend ν (Layer.total f Finset.univ) b a U) (u j) := by
  have hs (i : Site) (hi : f j i ≠ 0) : Layer.total f Finset.univ i ≠ 0 :=
    (total_ne h.pos _ _).mpr ⟨j,Finset.mem_univ _,hi⟩
  have hc : u j ≤ 4 * growth U * u j :=
    le_mul_of_one_le_left (h.nonneg j) (by linarith only [growth_one_le hu])
  refine ⟨h.nonneg j, ?_, extend_rows_active hν h.ha h.hb hu (h.pos j) hs (h.total j) hc
    (fun i hi => h.row i hi a (by simp) j), ?_⟩
  · refine le_trans (le_of_eq ?_) (h.total j)
    exact Finset.sum_congr rfl fun i hi => by
      rw [extend_active (hs i (Finsupp.mem_support_iff.mp hi)),
        extend_active (hs i (Finsupp.mem_support_iff.mp hi))]
  · refine extend_rows_active hν h.hb h.ha hu (h.pos j) hs ?_ hc
      (fun i hi => h.row i hi b (by simp) j)
    exact (le_of_eq (Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _)).trans (h.total j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer

open NonGaussian
open Free (Dose Legs edge)

variable {ν : State} {r : Dose} {a b : Site → ℝ} {P N : Legs} {U : ℝ} {i j k : Site}

private theorem entering_active (hν : Active ν)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hU : 0 ≤ U) (hi : r i = 0) (hj : r j ≠ 0) :
    edge ν i j ≤ extend ν r a b U i * extend ν r b a U j / 4 := by
  rw [extend_active hj, le_div_iff₀' (by norm_num : (0 : ℝ) < 4)]
  exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) (growth_one_le hU))
    (hν.twoPoint_nonneg _)).trans (extend_edge_active hν ha hb hU hi hj)

variable {K : Type} [Fintype K] {f : K → Dose} {u : K → ℝ}

theorem Interior.separated_active (h : Interior ν f a b u) (hν : Active ν)
    (hU : 0 ≤ U) : Free.Separated ν (Layer.total f Finset.univ)
      (extend ν (Layer.total f Finset.univ) a b U) (extend ν (Layer.total f Finset.univ) b a U)
      (Link ν f a b) where
  split _ _ _ hij := hij.split h
  bare i j hij := by
    by_cases hi : Layer.total f Finset.univ i = 0
    · by_cases hj : Layer.total f Finset.univ j = 0
      · have hb := (hij.2.resolve_left (not_not.mpr hi)).resolve_left (not_not.mpr hj)
        exact hb.trans (div_le_div_of_nonneg_right
          (mul_le_mul (le_extend_active hν h.ha h.hb hU i) (le_extend_active hν h.hb h.ha hU j)
            (h.hb j).le (extend_pos_active hν h.ha h.hb hU i).le) (by norm_num))
      exact entering_active hν h.ha h.hb hU hi hj
    by_cases hj : Layer.total f Finset.univ j = 0
    · have hs : edge ν i j = edge ν j i := by
        rw [edge, edge, ← neg_sub j i]
        exact StatisticalMechanics.PhaseDiagram.spinTwoPoint_neg
          hν.regular.reflection.stationary _
      rw [hs, mul_comm]
      exact entering_active hν h.hb h.ha hU hj hi
    rw [extend_active hi, extend_active hj]
    obtain ⟨m, _, hm⟩ := (total_ne h.pos _ _).mp hi
    obtain ⟨n, _, hn⟩ := (total_ne h.pos _ _).mp hj
    exact h.apart m n (fun e => hn (e ▸ (hij.1 m).resolve_left hm)) i j hm hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica

open NonGaussian

namespace Free

variable {ν : State} {v w : Dose} {a b : Site → ℝ} {c : ℝ} {S : Site → Site → Prop}

theorem row.of_le_active (h : row ν v a c) (hν : Active ν)
    (hw : w ≤ v) (ha : 0 ≤ a) : row ν w a c := by
  intro i
  let A := w.support ∪ v.support
  have he (z : Dose) (hz : z.support ⊆ A) :
      ∑ j ∈ z.support, edge ν i j * z j * a j = ∑ j ∈ A, edge ν i j * z j * a j :=
    Finsupp.sum_of_support_subset z hz (fun j t => edge ν i j * t * a j)
      (by intro j _; rw [mul_zero, zero_mul])
  refine le_trans ?_ (h i)
  rw [he w Finset.subset_union_left, he v Finset.subset_union_right]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hw j) (hν.twoPoint_nonneg _)) (ha j)

theorem Scale.of_le_active (h : Scale ν v a b) (hν : Active ν)
    (hw : w ≤ v) : Scale ν w a b where
  ha := h.ha
  hb := h.hb
  plus := h.plus.of_le_active hν hw (fun i => (h.ha i).le)
  minus := h.minus.of_le_active hν hw (fun i => (h.hb i).le)

end Free

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica
