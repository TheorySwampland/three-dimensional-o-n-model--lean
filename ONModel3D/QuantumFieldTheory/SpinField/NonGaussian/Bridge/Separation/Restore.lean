module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation.Localized

/-! Restore the reserved couplings. The pointwise and shell sums have
the same fixed mass, so every summand attains its lower bound. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation

open Filter MeasureTheory
open scoped Topology

variable {β : ℝ} [IsBoundaryPhase β]
  {ι : Type} {G : Site → ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}

private theorem fixed_sum {α : Type} {p : Filter α} [p.NeBot] {t : ℝ}
    {f : ι → α → ℝ} {a B : ι → ℝ} (hB : Summable B)
    (hb : ∀ i x, ‖f i x‖ ≤ B i) (hf : ∀ x, HasSum (fun i => f i x) t)
    (ha : ∀ i, Tendsto (f i) p (𝓝 (a i))) : HasSum a t := by
  have hs : Summable a := Summable.of_norm_bounded hB fun i =>
    le_of_tendsto (ha i).norm (Eventually.of_forall (hb i))
  have ht := tendsto_tsum_of_dominated_convergence (f := fun x i => f i x) hB ha
    (Eventually.of_forall fun x i => hb i x)
  have he : ∑' i, a i = t := tendsto_nhds_unique ht (tendsto_const_nhds.congr'
    (Eventually.of_forall fun x => (hf x).tsum_eq.symm))
  exact he ▸ hs.hasSum

theorem Shells.exact_sum (S : Shells G) {f : ι → Site → ℝ} {B : ι → ℝ} {t : ℝ}
    (hB : Summable B) (hb : ∀ i x, 0 ≤ f i x ∧ f i x ≤ B i)
    (hf : ∀ x, HasSum (fun i => f i x) t)
    (h : ∀ (U : Ultrafilter Site), (U : Filter Site) ≤ cofinite →
      ∀ i, ∃ a d : ℝ, Tendsto (f i) U (𝓝 a) ∧
        Tendsto (fun n => S.avg n (f i)) (Ultrafilter.of (atTop : Filter ℕ)) (𝓝 d) ∧ d ≤ a) :
    ∀ i, ∃ a : ℝ, Tendsto (f i) cofinite (𝓝 a) := by
  have fixed (U : Ultrafilter Site) (hu : (U : Filter Site) ≤ cofinite) :
      ∀ i, ∃ a : ℝ, Tendsto (f i) U (𝓝 a) ∧
        Tendsto (fun n => S.avg n (f i)) (Ultrafilter.of (atTop : Filter ℕ)) (𝓝 a) := by
    choose a d ha hd he using h U hu
    have hs : HasSum a t := fixed_sum hB
      (fun i x => by rw [Real.norm_eq_abs,abs_of_nonneg (hb i x).1]; exact (hb i x).2) hf ha
    have hd' : HasSum d t := by
      refine fixed_sum (f := fun i n => S.avg n (f i)) hB ?_ ?_ hd
      · intro i n
        have hp : 0 ≤ S.avg n (f i) :=
          (S.constant n 0).symm.le.trans ((S.finite n).mono fun x => (hb i x).1)
        rw [Real.norm_eq_abs,abs_of_nonneg hp]
        exact S.upper n fun x _ => (hb i x).2
      · intro n
        have ht := hasSum_sum (s := S.s n) fun x _ => (hf x).mul_left (S.weight n x)
        exact (S.constant n t) ▸ (show HasSum _ (S.avg n (fun _ => t)) from ht)
    intro i
    have hi : d i = a i := (he i).eq_or_lt.resolve_right fun hl =>
      (hd'.summable.tsum_lt_tsum he hl hs.summable).ne (hd'.tsum_eq.trans hs.tsum_eq.symm)
    exact ⟨a i,ha i,hi ▸ hd i⟩
  intro i
  obtain ⟨a,_,ha⟩ := fixed _ (Ultrafilter.of_le cofinite) i
  refine ⟨a,(tendsto_iff_ultrafilter _ _ _).mpr fun U hU => ?_⟩
  obtain ⟨b,hb',ht⟩ := fixed U hU i
  exact tendsto_nhds_unique ht ha ▸ hb'

/-- Apply the lower bound simultaneously with the same shell family.
The scalar is the strictly positive coefficient times the background
normalization, with the common partition factor absorbed. -/
theorem restore (hν : IsFreeBoundaryState β ν)
    {f : ι → Site → ℝ} {B : ι → ℝ} {t : ℝ}
    (hB : Summable B) (hb : ∀ i x, 0 ≤ f i x ∧ f i x ≤ B i)
    (hf : ∀ x, HasSum (fun i => f i x) t)
    (h : ∀ i, ∃ (K : Site → Site → ℝ) (c : ℝ), Localized (twoPoint ν) K ∧
      0 ≤ c ∧ ∀ x, f i x = c * relative (twoPoint ν) K 0 x) :
    ∀ i, ∃ a : ℝ, Tendsto (f i) cofinite (𝓝 a) := by
  obtain ⟨S⟩ := exists_shells hν
  refine S.exact_sum hB hb hf fun U hu i => ?_
  obtain ⟨K,c,hk,hc,he⟩ := h i
  obtain ⟨a,d,ha,hd,hl⟩ := hk.lower hν S U hu _ (Ultrafilter.of_le atTop)
  rw [funext he]
  refine ⟨c*a,c*d,ha.const_mul c,?_,mul_le_mul_of_nonneg_left hl hc⟩
  simp_rw [S.scaled]
  exact hd.const_mul c

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation
end
