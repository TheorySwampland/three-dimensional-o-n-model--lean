module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Moment
import Mathlib.Analysis.Normed.Group.Tannery

/-! Recover actual moments of a series of local letter readings by
passing its finite estimates through convergence in measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer

open Reference Reading Reading.Orbit MeasureTheory Finset Filter
open scoped Classical ENNReal Topology

variable {A : Type} [MeasurableSpace A]
    {q : Letters A}

section Moment

variable {p : ℕ}

theorem finite_lp {ι : Type} (V : Finset ι) (F : ι → Hilbert q) (hp : 1 ≤ p)
    (hf : ∀ i ∈ V, MemLp (F i) p q.toMeasure) :
    lpNorm (∑ i ∈ V, F i : Hilbert q) p q.toMeasure ≤
      ∑ i ∈ V, lpNorm (F i) p q.toMeasure := by
  have he : (⇑(∑ i ∈ V, F i)) =ᵐ[q.toMeasure] ∑ i ∈ V, ⇑(F i) := Lp.coeFn_finsetSum _ _
  rw [← toReal_eLpNorm,eLpNorm_congr_ae he,toReal_eLpNorm]
  exact lpNorm_sum_le hf (by exact_mod_cast hp)

theorem series_lp {F : ℕ → Hilbert q} (hp : 1 ≤ p) (hs : Summable F)
    (hf : ∀ i, MemLp (F i) p q.toMeasure)
    (ht : Summable (fun i => lpNorm (F i) p q.toMeasure)) :
    MemLp (∑' i, F i : Hilbert q) p q.toMeasure ∧
    lpNorm (∑' i, F i : Hilbert q) p q.toMeasure ≤ ∑' i, lpNorm (F i) p q.toMeasure := by
  have hh := tendstoInMeasure_of_tendsto_Lp hs.hasSum.tendsto_sum_nat
  let C := ∑' i, lpNorm (F i) p q.toMeasure
  have hc : 0 ≤ C := tsum_nonneg fun _ => lpNorm_nonneg
  have hbound : eLpNorm (∑' i, F i : Hilbert q) p q.toMeasure ≤ ENNReal.ofReal C := by
    refine eLpNorm_le_of_tendstoInMeasure (.of_forall fun n => ?_) hh
      (fun _ => (Lp.memLp _).aestronglyMeasurable)
    have hmem : MemLp (∑ i ∈ range n, F i : Hilbert q) p q.toMeasure := by
      have he : (⇑(∑ i ∈ range n, F i)) =ᵐ[q.toMeasure] ∑ i ∈ range n, ⇑(F i) :=
        Lp.coeFn_finsetSum _ _
      exact (memLp_finsetSum' _ (f := fun i => ⇑(F i)) fun i _ => hf i).ae_eq he.symm
    rw [← ofReal_lpNorm hmem]
    exact ENNReal.ofReal_le_ofReal ((finite_lp _ F hp fun i _ => hf i).trans
      (ht.sum_le_tsum _ fun _ _ => lpNorm_nonneg))
  exact ⟨hbound.trans_lt ENNReal.ofReal_lt_top,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq (ENNReal.toReal_ofReal hc)⟩

/-- Simultaneous convergence of a diagonal cut. Each radius is
eventually unchanged. The bound applies to the entire layer, including
its sum of translated copies, at the requested moment. -/
theorem diagonal {F : ℕ → Hilbert q} {G : ℕ → ℕ → Hilbert q} {a : ℕ → ℝ}
    (hp : 1 ≤ p) (hs : Summable F) (ha : Summable a)
    (hf : ∀ i, MemLp (F i) p q.toMeasure ∧ lpNorm (F i) p q.toMeasure ≤ a i)
    (hg : ∀ n i, MemLp (G n i) p q.toMeasure ∧ lpNorm (G n i) p q.toMeasure ≤ a i)
    (he : ∀ i, ∀ᶠ n in atTop, G n i = F i) :
    Tendsto (fun n => lpNorm ((∑ i ∈ range (n+1), G n i) - ∑' i, F i : Hilbert q)
      p q.toMeasure) atTop (𝓝 0) := by
  let D (n i : ℕ) := (if i < n+1 then G n i else 0) - F i
  have hd (n i : ℕ) : MemLp (D n i) p q.toMeasure ∧ lpNorm (D n i) p q.toMeasure ≤ 2*a i := by
    have hx : MemLp (if i < n+1 then G n i else 0 : Hilbert q) p q.toMeasure ∧
        lpNorm (if i < n+1 then G n i else 0 : Hilbert q) p q.toMeasure ≤ a i := by
      split
      · exact hg n i
      have hz := Lp.coeFn_zero ℝ 2 q.toMeasure
      refine ⟨MemLp.zero.ae_eq hz.symm,?_⟩
      rw [← toReal_eLpNorm,eLpNorm_congr_ae hz,eLpNorm_zero,ENNReal.toReal_zero]
      exact lpNorm_nonneg.trans (hf i).2
    refine ⟨(hx.1.sub (hf i).1).ae_eq (Lp.coeFn_sub _ _).symm,?_⟩
    unfold D
    rw [← toReal_eLpNorm,eLpNorm_congr_ae (Lp.coeFn_sub _ _),toReal_eLpNorm,two_mul]
    exact (lpNorm_sub_le hx.1 (by exact_mod_cast hp)).trans (add_le_add hx.2 (hf i).2)
  have hd' (n) : HasSum (D n) ((∑ i ∈ range (n+1), G n i) - ∑' i, F i) := by
    have h : HasSum (fun i => if i < n+1 then G n i else 0)
        (∑ i ∈ range (n+1), G n i) := by
      have hv : (∑ i ∈ range (n+1), if i < n+1 then G n i else 0) =
          ∑ i ∈ range (n+1), G n i :=
        sum_congr rfl fun _ hi => ite_eq_left (mem_range.mp hi)
      rw [← hv]
      exact hasSum_sum_of_ne_finset_zero (fun i hi => ite_eq_right (mt mem_range.mpr hi))
    exact h.sub hs.hasSum
  let d (n i : ℕ) := lpNorm (D n i) p q.toMeasure
  have hm (n i) : ‖d n i‖ ≤ 2*a i :=
    (Real.norm_of_nonneg lpNorm_nonneg).trans_le (hd n i).2
  have ht : Tendsto (fun n => ∑' i, d n i) atTop (𝓝 0) := by
    have hu : Tendsto (fun n => ∑' i, d n i) atTop (𝓝 (∑' _i : ℕ, (0:ℝ))) := by
      refine tendsto_tsum_of_dominated_convergence (ha.mul_left 2) ?_ (.of_forall hm)
      intro i
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [he i,eventually_ge_atTop i] with n hn hi
      unfold d D
      rw [ite_eq_left (Nat.lt_succ_of_le hi),hn,sub_self,← toReal_eLpNorm,
        eLpNorm_congr_ae (Lp.coeFn_zero ℝ 2 q.toMeasure),eLpNorm_zero,ENNReal.toReal_zero]
    simpa only [tsum_zero] using hu
  refine squeeze_zero (fun _ => lpNorm_nonneg) (fun n => ?_) ht
  rw [← (hd' n).tsum_eq]
  exact (series_lp hp (hd' n).summable (fun i => (hd n i).1)
    ((ha.mul_left 2).of_norm_bounded (hm n))).2

end Moment

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer
end
