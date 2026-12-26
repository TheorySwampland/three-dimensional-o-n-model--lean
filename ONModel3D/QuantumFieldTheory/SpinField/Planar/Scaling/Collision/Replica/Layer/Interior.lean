module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Extend

/-! Rows on inactive sites are consequences of the total cost.
At occupied sites the two extended weights are unchanged. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer

open NonGaussian
open Free (edge Dose)

variable {ν : State} {a b : Site → ℝ} {U : ℝ}

private theorem extend_rows (hν : IsFreeBoundaryState betaChi ν)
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
    refine (extend_row hν ha hb hU hq hs ht hi).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc (extend_pos hν ha hb hU i).le
  rw [extend_active hi]
  exact (le_of_eq (Finset.sum_congr rfl fun x hx => by
    rw [extend_active (hs x (Finsupp.mem_support_iff.mp hx))])).trans (hr i hi)

variable {K : Type} [Fintype K] {f : K → Dose} {u : K → ℝ}

theorem Interior.total_le (h : Interior ν f a b u) (hU : ∑ j, u j ≤ U) :
    ∑ i ∈ (Layer.total f Finset.univ).support, Layer.total f Finset.univ i * a i * b i ≤ U := by
  simp only [mul_assoc, sum_total f Finset.univ (fun i => a i * b i)]
  exact (Finset.sum_le_sum fun j _ => by simpa only [mul_assoc] using h.total j).trans hU

theorem Interior.scale (h : Interior ν f a b u) (hν : IsFreeBoundaryState betaChi ν)
    (hU : ∑ j, u j ≤ U) :
    Free.Scale ν (Layer.total f Finset.univ) (extend ν (Layer.total f Finset.univ) a b U)
      (extend ν (Layer.total f Finset.univ) b a U) := by
  have hu : 0 ≤ U := (Finset.sum_nonneg fun j _ => h.nonneg j).trans hU
  have hc : U ≤ 4 * growth U * (1/2) := by unfold growth; linarith only [hu]
  have hr := total_nonneg h.pos Finset.univ
  refine ⟨extend_pos hν h.ha h.hb hu, extend_pos hν h.hb h.ha hu,
    extend_rows hν h.ha h.hb hu hr (fun _ => id) (h.total_le hU) hc
      (fun i hi => h.rows i hi a (by simp)), ?_⟩
  refine extend_rows hν h.hb h.ha hu hr (fun _ => id) ?_ hc
    (fun i hi => h.rows i hi b (by simp))
  exact (le_of_eq (Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _)).trans (h.total_le hU)

theorem Interior.cost (h : Interior ν f a b u) (hν : IsFreeBoundaryState betaChi ν)
    (hu : 0 ≤ U) (j : K) :
    Free.Cost ν (f j) (extend ν (Layer.total f Finset.univ) a b U)
      (extend ν (Layer.total f Finset.univ) b a U) (u j) := by
  have hs (i : Site) (hi : f j i ≠ 0) : Layer.total f Finset.univ i ≠ 0 :=
    (total_ne h.pos _ _).mpr ⟨j,Finset.mem_univ _,hi⟩
  have hc : u j ≤ 4 * growth U * u j :=
    le_mul_of_one_le_left (h.nonneg j) (by linarith only [growth_one_le hu])
  refine ⟨h.nonneg j, ?_, extend_rows hν h.ha h.hb hu (h.pos j) hs (h.total j) hc
    (fun i hi => h.row i hi a (by simp) j), ?_⟩
  · refine le_trans (le_of_eq ?_) (h.total j)
    exact Finset.sum_congr rfl fun i hi => by
      rw [extend_active (hs i (Finsupp.mem_support_iff.mp hi)),
        extend_active (hs i (Finsupp.mem_support_iff.mp hi))]
  · refine extend_rows hν h.hb h.ha hu (h.pos j) hs ?_ hc
      (fun i hi => h.row i hi b (by simp) j)
    exact (le_of_eq (Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _)).trans (h.total j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer
