module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Field
public import Mathlib.Order.Filter.Curry

/-! Sum the scalar refinement errors before changing depth. At lag zero
this identifies the exact limiting column at the measured depth from
the fixed-depth cylinder limit without selecting a subsequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Finset Network Meet Selection.Path Selection.Path.Series
open Meet.Weight (start actual)
open Real (exp)
open scoped Topology

variable {ι X : Type} [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {w J : ℕ → ℝ}
    {K : ℕ → ℕ → Family ℕ X (Flow.Column X (ι → ℝ))}

theorem RefinedField.compare_depth (h : RefinedField l w J K) (n : ℕ) :
    ∃ C ≥ (1:ℝ), ∃ c > (0:ℝ), ∃ B ≥ (0:ℝ), ∀ᶠ s in l, ∀ i j : ℕ,
      Meet.Weight.start C i ≤ j → j ≤ actual w J s →
      ‖K i j s n - rawColumn w J K i s n‖ ≤ B * exp (-c * j) := by
  obtain ⟨C,hC,c,hc,B,hB,_,hb⟩ := h n
  have h₀ : 0 ≤ B / (1 - exp (-c)) + B :=
    add_nonneg (div_nonneg hB (sub_nonneg.mpr
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc)).le)) hB
  refine ⟨C,hC,c,hc,_,h₀,?_⟩
  filter_upwards [hb] with s hs i j hj hj'
  have hp : Refines c B j (K i j s n) (rawColumn w J K i s n) := by
    refine ⟨actual w J s,hj',fun d => K i d s n,rfl,?_,fun d hd => ?_⟩
    · rw [rawColumn,sub_self,norm_zero]
      exact mul_nonneg hB (Real.exp_pos _).le
    exact hs i d (hj.trans (mem_Ico.mp hd).1) (mem_Ico.mp hd).2
  exact hp.bound hc hB

theorem RefinedField.actual_limit (h : RefinedField l w J K)
    (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    {L : Flow.Column X (ι → ℝ)}
    (hL : Tendsto (fun z : ℕ × ℕ => origin (K 0 z.1 z.2)) (atTop.curry l) (𝓝 L)) :
    Tendsto (fun s => origin (lagCut w J (rawColumn w J K) 0 s)) l (𝓝 L) := by
  obtain ⟨C,_,c,hc,B,_,hb⟩ := h.compare_depth 0
  have ht := (Residue.Depth.room_limit hw (Contact.room hw hJ.nonneg hJ.room)).2
  have he : Tendsto (fun j : ℕ => exp (-c * j)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  have hu := he.const_mul B
  rw [mul_zero] at hu
  have hd : Tendsto (fun z : ℕ × ℕ => origin (rawColumn w J K 0 z.2) - origin (K 0 z.1 z.2))
      (atTop.curry l) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
      ((hu.comp tendsto_fst).mono_left curry_le_prod)
    rw [eventually_curry_iff]
    filter_upwards [eventually_ge_atTop (Meet.Weight.start C 0)] with j hj
    filter_upwards [hb,ht.eventually_ge_atTop j] with s hs hjs
    rw [norm_sub_rev]
    have hz := (K 0 j s 0 - rawColumn w J K 0 s 0).le_opNorm (fun _ => (0:X))
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_zero,mul_one] at hz
    exact hz.trans (hs 0 j (by simpa using hj) hjs)
  have hh := hd.add hL
  simp only [sub_add_cancel,zero_add] at hh
  rw [lagCut_zero]
  exact fun _ hs => (eventually_curry_iff.mp (hh.eventually hs)).exists.choose_spec

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold
end
