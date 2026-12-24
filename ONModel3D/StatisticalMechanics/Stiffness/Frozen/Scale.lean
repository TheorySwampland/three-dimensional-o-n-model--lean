module

public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Conditional
public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Amplitude
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The expected covariance of two signs at one scale. A family of separated
boxes near a path is either mostly weak, or mostly avoided by the exterior, or
joins the two signs to the exterior,
continuity/scalar-variance/projection.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen

open scoped Classical Topology
open Filter MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement (tendsto_box)

variable {A : Type*} [MeasurableSpace A] {P : Measure A} [IsProbabilityMeasure P]
  {a : A → Site → ℝ} {β η h K : ℝ}
  {r k n : ℕ} {F : Finset (Finset Site)} {δ : ℝ} {x y : Site}

/-- The overlaps of two copies on all large subfamilies. -/
def familyOverlap (β η : ℝ) (r k n : ℕ) (F : Finset (Finset Site)) (a : Site → ℝ) : ℝ :=
  ∑ C ∈ F, ∑ S ∈ C.powerset.filter (fun S => k ≤ 4*S.card),
    2 * overlap (box n) (bond β a) (site η a) (Scalar.cells r S) a

theorem familyOverlap_nonneg (β η : ℝ) (r k n : ℕ) (F : Finset (Finset Site)) (a : Site → ℝ) :
    0 ≤ familyOverlap β η r k n F a :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg zero_le_two (overlap_nonneg _ _ _ _ _)

theorem IsSignal.integrable_overlap (hs : IsSignal P a β η h K) (Λ U : Finset Site) :
    Integrable (fun ω => overlap Λ (bond β (a ω)) (site η (a ω)) U (a ω)) P :=
  Integrable.of_bound (hs.measurable_overlap Λ U).aestronglyMeasurable 1
    (ae_of_all _ fun _ => (abs_of_nonneg (overlap_nonneg _ _ _ _ _)).trans_le
      (overlap_le_one _ _ _ _ _))

theorem IsSignal.integrable_family (hs : IsSignal P a β η h K) (r k n : ℕ)
    (F : Finset (Finset Site)) : Integrable (fun ω => familyOverlap β η r k n F (a ω)) P :=
  integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
    (hs.integrable_overlap _ _).const_mul 2

theorem IsSignal.integral_family (hs : IsSignal P a β η h K) (r k n : ℕ)
    (F : Finset (Finset Site)) : (∫ ω, familyOverlap β η r k n F (a ω) ∂P) =
      ∑ C ∈ F, ∑ S ∈ C.powerset.filter (fun S => k ≤ 4*S.card),
        2 * ∫ ω, overlap (box n) (bond β (a ω)) (site η (a ω)) (Scalar.cells r S) (a ω) ∂P := by
  unfold familyOverlap
  rw [integral_finsetSum _ fun C _ => integrable_finsetSum _ fun S _ =>
    (hs.integrable_overlap _ _).const_mul 2]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [integral_finsetSum _ fun S _ => (hs.integrable_overlap _ _).const_mul 2]
  exact Finset.sum_congr rfl fun S _ => integral_const_mul _ _

omit [IsProbabilityMeasure P] in
theorem IsSignal.measurable_weak (hs : IsSignal P a β η h K) (r k : ℕ) (δ : ℝ)
    (F : Finset (Finset Site)) : MeasurableSet (Weak a r k δ F) := by
  have he : Weak a r k δ F = ⋃ C ∈ F, ⋃ B ∈ C.powerset.filter (fun B => k ≤ 2*B.card),
      ⋂ c ∈ B, ⋃ x ∈ move c (box r), {ω | a ω x < δ} := by
    ext ω
    simp only [Weak, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Finset.mem_filter,
      Finset.mem_powerset, exists_prop, and_assoc]
  rw [he]
  exact Finset.measurableSet_biUnion _ fun C _ => Finset.measurableSet_biUnion _ fun B _ =>
    Finset.measurableSet_biInter _ fun c _ => Finset.measurableSet_biUnion _ fun x _ =>
      measurableSet_lt (hs.measurable x) measurable_const

omit [MeasurableSpace A] in
/-- The covariance at fixed amplitudes, inside a large cube. -/
theorem covariance_point (hβ : 0 ≤ β) (hη : 0 ≤ η) (hδ : 0 ≤ δ) {a : A → Site → ℝ} {ω : A}
    (ha : ∀ x, a ω x ∈ Set.Icc (0:ℝ) 1) {L : ℕ} (hl : dist x y = (L:ℝ))
    (hgood : ∀ C ∈ F, C.card = k ∧ Scalar.Separated r C)
    (hpath : ∀ P : Set Site, x ∈ P →
      (∀ p ∈ P, ∀ a : ℕ, 2*a ≤ L → ∃ q ∈ P, dist p q = (a:ℝ)) →
      ∃ C ∈ F, ∀ c ∈ C, ∃ p ∈ P, p ∈ move c (box r))
    (hx : x ∈ box n) (hy : y ∈ box n) (hi : ∀ C ∈ F, Scalar.cells r C ⊆ box n) :
    covariance (box n) (bond β (a ω)) (site η (a ω)) x y ≤
      (1 - success (β * (δ*δ)) r)^(k/4) + familyOverlap β η r k n F (a ω) +
        2 * (Weak a r k δ F).indicator (fun _ => (1:ℝ)) ω := by
  have hJ := bond_nonneg hβ fun x => (ha x).1
  have hq : 0 ≤ (1 - success (β * (δ*δ)) r)^(k/4) :=
    pow_nonneg (sub_nonneg.mpr (success_le _ _)) _
  by_cases hw : ω ∈ Weak a r k δ F
  · rw [Set.indicator_of_mem hw]
    linarith only [covariance_le_two (J := bond β (a ω)) (box n) (site η (a ω)) x y, hq,
      familyOverlap_nonneg β η r k n F (a ω)]
  · rw [Set.indicator_of_notMem hw, mul_zero, add_zero]
    refine covariance_le (mul_nonneg hβ (mul_nonneg hδ hδ)) hJ
      (site_nonneg hη fun x => (ha x).1) (a ω) hx hy hl hgood hpath hi fun C hC B hB hkB => ?_
    by_contra hn
    refine hw ⟨C, hC, B, hB, hkB, fun c hc => ?_⟩
    by_contra hc'
    push Not at hc'
    refine hn ⟨c, hc, fun e h₁ h₂ => mul_le_mul_of_nonneg_left ?_ hβ⟩
    exact mul_le_mul (hc' _ h₁) (hc' _ h₂) hδ (ha _).1

theorem IsSignal.tendsto_integral_covariance (hs : IsSignal P a β η h K) (hβ : 0 ≤ β)
    (x y : Site) :
    Tendsto (fun n => ∫ ω, covariance (box n) (bond β (a ω)) (site η (a ω)) x y ∂P)
      atTop (𝓝 (∫ ω, signCovariance β η (a ω) x y ∂P)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => 2)
    (fun n => (hs.measurable_covariance (box n) x y).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun ω => ?_)
    (ae_of_all _ fun ω => tendsto_covariance hβ (fun z => (hs.range ω z).1) x y)
  rw [Real.norm_of_nonneg (covariance_nonneg (bond_nonneg hβ fun z => (hs.range ω z).1) _ _ _ _)]
  exact covariance_le_two _ _ _ _

theorem IsSignal.eventually_family (hs : IsSignal P a β η h K) (hβ : 0 ≤ β)
    (hh : h ∈ Set.Ioc (0:ℝ) 1) (hK : 0 < K) (hk : 0 < k) (r : ℕ) (F : Finset (Finset Site))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ C ∈ F,
      ∀ S ∈ C.powerset.filter (fun S => k ≤ 4*S.card),
        (∫ ω, overlap (box n) (bond β (a ω)) (site η (a ω)) (Scalar.cells r S) (a ω) ∂P) ≤
          2 * Real.exp (-(h^4 / (1024*K)) * ((Scalar.cells r S).card:ℝ)^2 /
            rows (Scalar.cells r S)) + ε := by
  refine (eventually_all_finset _).mpr fun C _ => (eventually_all_finset _).mpr fun S hS =>
    hs.expected_overlap_le hβ hh hK ?_ hε
  have hS' := (Finset.mem_filter.mp hS).2
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  exact ⟨c, Scalar.center_mem_cells r hc⟩

/-- The bound at one scale, for a radius chosen from the constants. -/
theorem IsSignal.scale_le (hs : IsSignal P a β η h K) (hβ : 0 ≤ β) (hη : 0 ≤ η)
    (hh : h ∈ Set.Ioc (0:ℝ) 1) (hK : 0 < K) (hr : 1 ≤ r)
    (hrc : Scalar.badRate * Scalar.spreadEnergy ≤ h^4 / (1024*K) * (r:ℝ)) (hδ : 0 ≤ δ)
    (hsp : IsSparse P a δ (sparseRate r)) {L : ℕ} (hl : dist x y = (L:ℝ)) (hL : 2*r ≤ L) :
    ∃ k : ℕ, L < 32*r*k^4 ∧ (∫ ω, signCovariance β η (a ω) x y ∂P) ≤
      (1 - success (β * (δ*δ)) r)^(k/4) + 6 * Real.exp (-(k:ℝ)) := by
  obtain ⟨k, F, hk, _, hsize, hcard, hgood, hpath⟩ := Scalar.exists_spread x hr hL
  refine ⟨k, hsize, ?_⟩
  have hg' (C) (hC : C ∈ F) : C.card = k ∧ Scalar.Separated r C :=
    ⟨(hgood C hC).1, (hgood C hC).2.1⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  let M := 2 * (2 * (Scalar.spreadCount:ℝ))^k
  have hM : 0 < M := by
    have : (0:ℝ) < Scalar.spreadCount := Nat.cast_pos.mpr Scalar.spreadCount_pos
    unfold M
    positivity
  have hinside : ∀ᶠ n in atTop, ∀ C ∈ F, Scalar.cells r C ⊆ box n :=
    (eventually_all_finset _).mpr fun C _ => eventually_subset_box (Scalar.cells r C)
  refine le_of_tendsto (hs.tendsto_integral_covariance hβ x y) ?_
  filter_upwards [hs.eventually_family hβ hh hK hk r F (div_pos hε hM), hinside,
    eventually_subset_box {x,y}] with n h₁ hi hxy
  have hind : Integrable ((Weak a r k δ F).indicator fun _ => (1:ℝ)) P :=
    (integrable_const _).indicator (hs.measurable_weak r k δ F)
  have hQ := hs.integrable_family r k n F
  have hi₁ : Integrable (fun ω => (1 - success (β * (δ*δ)) r)^(k/4) +
      familyOverlap β η r k n F (a ω)) P := (integrable_const _).add hQ
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => covariance_nonneg
    (bond_nonneg hβ fun z => (hs.range ω z).1) _ _ _ _) (hi₁.add (hind.const_mul 2))
    (ae_of_all _ fun ω => covariance_point hβ hη hδ (hs.range ω) hl hg' hpath
      (hxy (by simp)) (hxy (by simp)) hi)).trans ?_
  have h₂ := family_overlap_le (r := r) (c := h^4 / (1024*K)) (O := fun U => ∫ ω, overlap (box n)
    (bond β (a ω)) (site η (a ω)) U (a ω) ∂P) (by have := hh.1; positivity) hr hrc hk
    (div_pos hε hM).le hcard hgood h₁
  rw [← hs.integral_family] at h₂
  have h₃ := weak_le hsp hcard hg'
  have h₄ : (∫ ω, (Weak a r k δ F).indicator (fun _ => (1:ℝ)) ω ∂P) = P.real (Weak a r k δ F) :=
    integral_indicator_one (hs.measurable_weak r k δ F)
  have h₅ : 2 * (2 * (Scalar.spreadCount:ℝ))^k * (ε/M) = ε := mul_div_cancel₀ _ hM.ne'
  rw [integral_add' hi₁ (hind.const_mul 2), integral_add (integrable_const _) hQ,
    integral_const_mul, integral_const, probReal_univ, one_smul, h₄]
  rw [h₅] at h₂
  linarith only [h₂, h₃]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen
end
