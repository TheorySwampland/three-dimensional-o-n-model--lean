module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Tree
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The likelihood of a protocol of binary reports: positivity, bounds, and the sum over
the later reports. See non-gaussianity/positive/active.md, the clocks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report

open MeasureTheory Finset

/-- Measurable signals with values in `[-1, 1]`. -/
structure Regular {V Ω : Type} [MeasurableSpace Ω] (q : V → Ω → ℝ) (μ : Measure Ω) : Prop where
  measurable : ∀ x, AEStronglyMeasurable (q x) μ
  bound : ∀ x ω, |q x ω| ≤ 1

variable {V Ω : Type} {K k l m : ℕ} [MeasurableSpace Ω] {P : Protocol V K} {q : V → Ω → ℝ}
  {μ : Measure Ω} {ξ : Record K} {ω : Ω}

theorem factor_mem {g t : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1/2) (ht : |t| ≤ 1) (b : Bool) :
    1/2 ≤ 1 + g * sign b * t ∧ 1 + g * sign b * t ≤ 2 := by
  obtain ⟨h1, h2⟩ := abs_le.mp ht
  rcases sign_eq b with h | h <;> rw [h] <;> constructor <;> nlinarith

omit [MeasurableSpace Ω] in
theorem Protocol.like_zero : P.like q 0 ξ ω = 1 := by
  simp [Protocol.like]

omit [MeasurableSpace Ω] in
theorem Protocol.like_succ (i : Fin K) : P.like q (i.val + 1) ξ ω =
    P.like q i.val ξ ω * (1 + P.gain i ξ * sign (ξ i) * q (P.site i) ω) := by
  have h : Finset.univ.filter (fun l : Fin K => l.val < i.val + 1) =
      insert i (Finset.univ.filter fun l : Fin K => l.val < i.val) := by
    ext l
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  rw [Protocol.like, h, Finset.prod_insert (by simp), mul_comm]
  rfl

omit [MeasurableSpace Ω] in
theorem Protocol.known_like (ω : Ω) : Known k fun ξ => P.like q k ξ ω := fun ξ ξ' h =>
  Finset.prod_congr rfl fun l hl => by
    have hl' := (Finset.mem_filter.mp hl).2
    rw [P.adapted l ξ ξ' (h.mono hl'.le), h l hl']

theorem Protocol.like_pos (hq : Regular q μ) (k : ℕ) (ξ : Record K) (ω : Ω) :
    0 < P.like q k ξ ω := Finset.prod_pos fun l _ =>
  (by norm_num : (0:ℝ) < 1/2).trans_le
    (factor_mem (P.nonneg l ξ) (P.le_half l ξ) (hq.bound _ ω) (ξ l)).1

theorem Protocol.like_le (hq : Regular q μ) (k : ℕ) (ξ : Record K) (ω : Ω) :
    P.like q k ξ ω ≤ 2 ^ K := by
  refine (Finset.prod_le_prod₀ (fun l _ => ?_) fun l _ =>
    (factor_mem (P.nonneg l ξ) (P.le_half l ξ) (hq.bound _ ω) (ξ l)).2).trans ?_
  · exact (by norm_num : (0:ℝ) ≤ 1/2).trans
      (factor_mem (P.nonneg l ξ) (P.le_half l ξ) (hq.bound _ ω) (ξ l)).1
  · rw [Finset.prod_const]
    exact pow_le_pow_right₀ (by norm_num) ((Finset.card_filter_le _ _).trans (by simp))

theorem Protocol.like_measurable (hq : Regular q μ) (k : ℕ) (ξ : Record K) :
    AEStronglyMeasurable (P.like q k ξ) μ := by
  unfold Protocol.like
  exact Finset.aestronglyMeasurable_fun_prod _ fun l _ =>
    aestronglyMeasurable_const.add ((hq.measurable _).const_mul _)

theorem Protocol.like_bound (hq : Regular q μ) (k : ℕ) (ξ : Record K) :
    ∀ᵐ ω ∂μ, ‖P.like q k ξ ω‖ ≤ 2 ^ K := ae_of_all _ fun ω => by
  rw [Real.norm_of_nonneg (P.like_pos hq k ξ ω).le]
  exact P.like_le hq k ξ ω

theorem Protocol.integrable_mul (hq : Regular q μ) (k : ℕ) (ξ : Record K) {F : Ω → ℝ}
    (hF : Integrable F μ) : Integrable (fun ω => F ω * P.like q k ξ ω) μ :=
  hF.mul_bdd (P.like_measurable hq k ξ) (P.like_bound hq k ξ)

theorem Regular.integrable_mul (hq : Regular q μ) (x : V) {F : Ω → ℝ} (hF : Integrable F μ) :
    Integrable (fun ω => F ω * q x ω) μ :=
  hF.mul_bdd (hq.measurable x) (ae_of_all _ fun ω => hq.bound x ω)

theorem Regular.integrable [IsFiniteMeasure μ] (hq : Regular q μ) (x : V) :
    Integrable (q x) μ :=
  Integrable.of_bound (hq.measurable x) 1 (ae_of_all _ fun ω => hq.bound x ω)

omit [MeasurableSpace Ω] in
/-- The later reports have total mass one, for every configuration. -/
theorem Protocol.sum_like (hkm : k ≤ m) (hml : m ≤ l) (hl : l ≤ K) {X : Record K → ℝ}
    (hX : Known m X) (ξ : Record K) (ω : Ω) :
    ∑ ξ' ∈ block k ξ, X ξ' * P.like q l ξ' ω = ∑ ξ' ∈ block k ξ, X ξ' * P.like q m ξ' ω := by
  induction l, hml using Nat.le_induction with
  | base => rfl
  | succ l hml ih =>
    rw [← ih (by omega)]
    have h1 := sum_sign (k := k) (i := ⟨l, hl⟩) (hkm.trans hml)
      (((hX.mono hml).comp₂ (P.known_like (q := q) (k := l) ω) (· * ·)).comp₂
        (P.adapted ⟨l, hl⟩) (· * ·)) ξ
    have h2 (η : Record K) : X η * P.like q (l+1) η ω = X η * P.like q l η ω +
        q (P.site ⟨l, hl⟩) ω * (X η * P.like q l η ω * P.gain ⟨l, hl⟩ η * sign (η ⟨l, hl⟩)) := by
      rw [P.like_succ ⟨l, hl⟩]
      ring
    simp only [h2]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, h1, mul_zero, add_zero]

/-- The mass of the first `k` reports. -/
def Protocol.mass (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω) (k : ℕ)
    (ξ : Record K) : ℝ := ∫ ω, P.like q k ξ ω ∂μ

variable [IsProbabilityMeasure μ]

theorem Protocol.integrable_like (hq : Regular q μ) (k : ℕ) (ξ : Record K) :
    Integrable (P.like q k ξ) μ :=
  Integrable.of_bound (P.like_measurable hq k ξ) _ (P.like_bound hq k ξ)

theorem Protocol.mass_pos (hq : Regular q μ) (k : ℕ) (ξ : Record K) : 0 < P.mass q μ k ξ := by
  rw [Protocol.mass, integral_pos_iff_support_of_nonneg (fun ω => (P.like_pos hq k ξ ω).le)
    (P.integrable_like hq k ξ)]
  have h : Function.support (P.like q k ξ) = Set.univ :=
    Set.eq_univ_of_forall fun ω => (P.like_pos hq k ξ ω).ne'
  simp [h]

theorem Protocol.mass_zero : P.mass q μ 0 ξ = 1 := by
  simp [Protocol.mass, Protocol.like_zero]

omit [IsProbabilityMeasure μ] in
/-- The integral over the later reports of a function known after `m` reports. -/
theorem Protocol.sum_integral (hq : Regular q μ) (hkm : k ≤ m) (hm : m ≤ K)
    {Φ : Record K → Ω → ℝ} (hΦ : ∀ ω, Known m fun ξ => Φ ξ ω)
    (hi : ∀ ξ, Integrable (Φ ξ) μ) (ξ : Record K) :
    ∑ ξ' ∈ block k ξ, ∫ ω, Φ ξ' ω * P.like q K ξ' ω ∂μ =
      ∑ ξ' ∈ block k ξ, ∫ ω, Φ ξ' ω * P.like q m ξ' ω ∂μ := by
  rw [← integral_finsetSum _ fun ξ' _ => P.integrable_mul hq K ξ' (hi ξ'),
    ← integral_finsetSum _ fun ξ' _ => P.integrable_mul hq m ξ' (hi ξ')]
  exact integral_congr_ae (ae_of_all _ fun ω => P.sum_like hkm hm le_rfl (hΦ ω) ξ ω)

theorem Protocol.sum_mass (hq : Regular q μ) (hk : k ≤ K) (ξ : Record K) :
    ∑ ξ' ∈ block k ξ, P.mass q μ K ξ' = #(block k ξ) * P.mass q μ k ξ := by
  have h := P.sum_integral hq le_rfl hk (Φ := fun _ _ => 1) (fun _ => known_const 1)
    (fun _ => integrable_const 1) ξ
  simp only [one_mul] at h
  refine h.trans ?_
  rw [← nsmul_eq_mul]
  refine Finset.sum_eq_card_nsmul fun ξ' h' => ?_
  exact integral_congr_ae (ae_of_all _ fun ω =>
    P.known_like ω ξ' ξ (mem_block.mp h').symm)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report
end
