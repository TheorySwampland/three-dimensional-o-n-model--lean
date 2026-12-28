module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport.Choose

/-! A countable sequence of finite comparisons is enough. Completeness
at the single reference law is used only to take the limit of the
Cauchy window preparations. The moving spaces need not be complete. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport

open Filter Metric Set
open scoped Topology InnerProductSpace

variable {X I : Type*} [TopologicalSpace X] {F : X → Fiber} {p : X} {k : ℕ}
    {w : ∀ q : X, I → (F q).E}

theorem Prepared.limit [CompleteSpace (F p).E] (h : Prepared F w p k)
    (hr : Readings F w p) (hf : ∃ᶠ q in 𝓝 p, k ≤ (F q).multiplicity) :
    ∃ y : Fin k → (F p).E, Orthonormal ℝ y ∧
      ∀ i, y i ∈ (F p).invariant ∧ y i ∈ level (F p).heat 3 := by
  let ε := fun n : ℕ => 1 / (n + 1 : ℝ)
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨v,hv,hd⟩ := h.coherent hr hf ε (fun _ => by unfold ε; positivity)
    (fun _ => div_le_self zero_le_one (le_add_of_nonneg_left (by positivity)))
  have hc (i) : CauchySeq (fun n => v n i) := by
    refine Metric.cauchySeq_iff.mpr fun δ hδ => ?_
    obtain ⟨N,hN⟩ := eventually_atTop.mp (he.eventually_lt_const (half_pos hδ))
    exact ⟨N,fun n hn m hm => (hd i n m).trans_lt
      ((add_lt_add (hN n hn) (hN m hm)).trans_eq (add_halves _))⟩
  choose y hy using fun i => cauchySeq_tendsto_of_complete (hc i)
  have ht := he.const_mul 3
  rw [mul_zero] at ht
  exact ⟨y,Errors.limit ht hv (tendsto_pi_nhds.mpr hy)⟩

theorem Prepared.frameSizeAt [CompleteSpace (F p).E] (h : Prepared F w p k)
    (hr : Readings F w p) : FrameSizeAt F p k := by
  by_cases hf : ∃ᶠ q in 𝓝 p, k ≤ (F q).multiplicity
  · obtain ⟨y,ho,hy⟩ := h.limit hr hf
    refine ⟨range y,(finite_range y).isCompact,fun ε hε =>
      Eventually.of_forall fun _ _ _ _ => ⟨y,fun i => ⟨i,rfl⟩,?_,?_,?_⟩⟩
    · intro i j
      rw [orthonormal_iff_ite.mp ho,sub_self,abs_zero]
      exact hε.le
    · intro i
      have he : (F p).heat (y i) = Real.exp (-3) • y i :=
        Module.End.mem_eigenspace_iff.mp (hy i).2
      rw [he,sub_self,norm_zero]
      exact hε.le
    · intro i
      rw [infDist_zero_of_mem (hy i).1]
      exact hε.le
  refine ⟨∅,isCompact_empty,fun _ _ => ?_⟩
  filter_upwards [not_frequently.mp hf] with q hq x hx ho
  exact (hq ((F q).le_multiplicity hx ho)).elim

theorem Covers.frameSizeAt [CompleteSpace (F p).E] (h : Covers F w p k)
    (hr : Readings F w p) {B : ℝ} (hB : ∀ᶠ q in 𝓝 p, ‖(F q).heat‖ ≤ B) :
    FrameSizeAt F p k :=
  (h.prepared hB).frameSizeAt hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport
