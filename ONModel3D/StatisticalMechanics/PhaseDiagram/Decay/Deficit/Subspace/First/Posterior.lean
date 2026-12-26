module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.First.Prediction
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.History.Event

/-! Uniform transfer of single-site predictions to the prefixes of the observation protocol. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open MeasureTheory Finset Report Screen Table.Moment

variable {N : ℕ+} {V : Type} {K n l b : ℕ} {P : Protocol V K} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {p : ℤ} {q : V → SpinConfiguration N → ℝ} {ξ : Record K}
    {u t v : ℝ} {S : Finset Site} {X : Site → SpinConfiguration N → ℝ}

/-- The functional at a prefix of the reports. -/
def current (P : Protocol V K) (q : V → SpinConfiguration N → ℝ)
    (ν : ProbabilityMeasure (SpinConfiguration N)) (l : ℕ) (ξ : Record K)
    (F : SpinConfiguration N → ℝ) : ℝ :=
  P.cond q ν.toMeasure l (fun _ => F) ξ

theorem current_past (hq : Signal q) (hb : b ≤ K) (hl : l ≤ b)
    (hp : ∀ i : Fin K, i.val < b → Measurable[past N p] (q (P.site i)))
    {F : SpinConfiguration N → ℝ} (hF : Bounded F) :
    current P q ν l ξ F =
      ∫ σ, ∫ τ, F τ ∂draw ν p σ ∂posterior P q ν.toMeasure l ξ := by
  rw [← cond_eq_posterior (hq.regular _) ((draw_past ν p).tame (tame hF)).integrable]
  simpa only [current, one_mul] using cond_past (ξ := ξ) hq (draw_past ν p) hl hb hp
    (G := fun _ _ => 1) (H := fun _ => F)
    (fun _ => measurable_const) (fun _ => tame_const _) (fun _ => tame hF)
    (fun _ => known_const _) (known_const _)

theorem current_length (hq : Signal q) (hb : b ≤ K) (hl : l ≤ b)
    (hp : ∀ i : Fin K, i.val < b → Measurable[past N p] (q (P.site i)))
    (hX : ∀ x, Bounded (X x)) (n : ℕ) :
    (∑ x ∈ S, current P q ν l ξ (X x)^2)^n ≤
      current P q ν l ξ (fun σ => estimate ν p S X σ ^ n) := by
  let ρ := posterior P q ν.toMeasure l ξ
  have : IsProbabilityMeasure ρ := probability_posterior (hq.regular _)
  have h (x) := bounded ((draw_past ν p).tame (tame (hX x)))
  have hs : (∑ x ∈ S, current P q ν l ξ (X x)^2) ≤ ∫ σ, estimate ν p S X σ ∂ρ := by
    unfold estimate
    rw [integral_finsetSum _ (fun x _ => ((h x).pow 2).integrable _)]
    exact sum_le_sum fun x _ => by rw [current_past hq hb hl hp (hX x)]; exact sq_integral_le ρ (h x)
  rw [current, cond_eq_posterior (hq.regular _) (((estimate_bounded hX).pow n).integrable _)]
  exact (pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) hs _).trans
    (pow_integral_le (estimate_bounded hX) estimate_nonneg ρ n)

theorem Predicted.outside (h : Predicted ν p S X n u) (hn : 1 ≤ n) (ht : 0 < t)
    (hv : u^(2*n) ≤ t^(2*n) * v) (hq : Signal q) (hb : b ≤ K)
    (hp : ∀ i : Fin K, i.val < b → Measurable[past N p] (q (P.site i)))
    (hX : ∀ x, Bounded (X x)) :
    Outside P q ν.toMeasure v fun ξ => ∀ l ≤ b,
      Real.sqrt (∑ x ∈ S, current P q ν l ξ (X x)^2) ≤ t := by
  have hh := Outside.maximal P (hq.regular ν.toMeasure)
    (fun σ => pow_nonneg (estimate_nonneg (ν := ν) (p := p) (S := S) (X := X) σ) n)
    (((estimate_bounded hX).pow n).integrable _) (by positivity : 0 < t^(2*n))
    ((show _ ≤ u^(2*n) from h).trans hv)
  refine hh.imp fun ξ hξ l hl => Real.sqrt_le_iff.mpr ⟨ht.le, ?_⟩
  refine (pow_le_pow_iff_left₀ (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg t)
    (show n ≠ 0 by omega)).mp ?_
  rw [← pow_mul]
  exact (current_length hq hb hl hp hX n).trans (hξ l (hl.trans hb))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
