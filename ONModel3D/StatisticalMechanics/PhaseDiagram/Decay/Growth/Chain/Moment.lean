module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Positivity

/-! The first and the second moment of the marks of the open chain from
their separated moments of one odd order, non-gaussianity/twoplane/average.md.
The second moment is interpolated between the first and the highest one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Chain

open Filter MeasureTheory
open scoped unitInterval
open QuantumFieldTheory.SpinField.NonGaussian (NearLeg.MarkedLaw NearLeg.integral_lower)

/-- Hölder's inequality between the first and the `m`-th moment. -/
theorem interpolate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {W : Ω → ℝ} (hW : Measurable W) (h₀ : ∀ s, 0 ≤ W s) {C : ℝ} (hC : ∀ s, W s ≤ C)
    {m : ℕ} (hm : 3 ≤ m) :
    (∫ s, W s ^ 2 ∂μ) ≤ (∫ s, W s ∂μ) ^ (((m:ℝ)-2)/((m:ℝ)-1)) * (∫ s, W s ^ m ∂μ) ^ (1/((m:ℝ)-1)) := by
  have h₃ : (3:ℝ) ≤ m := by exact_mod_cast hm
  have h₁ : (0:ℝ) < (m:ℝ)-1 := by linarith
  have h₂ : (0:ℝ) < (m:ℝ)-2 := by linarith
  let p := ((m:ℝ)-1)/((m:ℝ)-2)
  let q := (m:ℝ)-1
  let α := ((m:ℝ)-2)/((m:ℝ)-1)
  have hα : 0 ≤ α := div_nonneg h₂.le h₁.le
  have hα' : 0 ≤ 2 - α := by
    have : α ≤ 1 := (div_le_one h₁).mpr (by linarith)
    linarith
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div h₂).mpr (by linarith),?_⟩
    unfold p q
    rw [inv_div,← one_div,← add_div]
    exact (div_eq_one_iff_eq h₁.ne').mpr (by ring)
  have hb (r : ℝ) (hr : 0 ≤ r) (e : ENNReal) : MemLp (fun s => W s ^ r) e μ :=
    MemLp.of_bound (hW.pow_const r).aestronglyMeasurable (C ^ r) (Eventually.of_forall fun s => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (h₀ s) _)]
      exact Real.rpow_le_rpow (h₀ s) (hC s) hr)
  have he := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hpq
    (f := fun s => W s ^ α) (g := fun s => W s ^ (2-α))
    (Eventually.of_forall fun s => Real.rpow_nonneg (h₀ s) _)
    (Eventually.of_forall fun s => Real.rpow_nonneg (h₀ s) _) (hb _ hα _) (hb _ hα' _)
  have hl (s : Ω) : W s ^ α * W s ^ (2-α) = W s ^ 2 := by
    rw [← Real.rpow_add_of_nonneg (h₀ s) hα hα',add_sub_cancel,← Real.rpow_natCast]
    rfl
  have hf (s : Ω) : (W s ^ α) ^ p = W s := by
    rw [← Real.rpow_mul (h₀ s),show α * p = 1 by unfold α p; field_simp,Real.rpow_one]
  have hg (s : Ω) : (W s ^ (2-α)) ^ q = W s ^ m := by
    rw [← Real.rpow_mul (h₀ s),show (2-α) * q = (m:ℝ) by unfold α q; field_simp; ring,
      Real.rpow_natCast]
  simp only [hl,hf,hg] at he
  rwa [show 1/p = ((m:ℝ)-2)/((m:ℝ)-1) from one_div_div _ _] at he

/-- The total mark in a finite set. -/
def total (S : Finset Site) (s : Site → I) : ℝ := ∑ x ∈ S, (s x : ℝ)

theorem total_nonneg (S : Finset Site) (s : Site → I) : 0 ≤ total S s :=
  Finset.sum_nonneg fun x _ => (s x).2.1

theorem total_le (S : Finset Site) (s : Site → I) : total S s ≤ S.card := by
  refine (Finset.sum_le_card_nsmul S _ 1 fun x _ => (s x).2.2).trans_eq ?_
  rw [nsmul_eq_mul,mul_one]

theorem measurable_total (S : Finset Site) : Measurable (total S) :=
  Finset.measurable_sum S fun x _ => measurable_subtypeVal.comp (measurable_pi_apply x)

/-- The two moments from the separated moments of order `m`. The constant
depends on `m`, `ρ` and the loss `a` in the hypotheses only. -/
theorem exists_moment {m : ℕ} (hm : 3 ≤ m) {ρ a : ℝ} (hg : 3 < (3-ρ) * (m:ℝ)) (ha : 2 ≤ a) :
    ∃ K : ℝ, 0 < K ∧ ∀ (μ : Measure (Site → I)) [IsFiniteMeasure μ] (S : Finset Site) (R : ℕ) (U Z : ℝ),
      0 < R → S ⊆ box R → 0 < U → 0 < Z → μ.real Set.univ ≤ 2 → 1 ≤ Z * ((R:ℝ)^ρ * U)^m →
      (∀ l : ℕ, 1 ≤ l → l ≤ R → ∀ w : List Site, w.length = m → (∀ z ∈ w, z ∈ S) →
        w.Pairwise (fun x y => (l:ℝ) ≤ dist x y) →
        (∫ s, (w.map fun x => (s x : ℝ)).prod ∂μ) ≤ a * (Z * ((R:ℝ)^ρ * U)^m * ((l:ℝ)^(-ρ))^m)) →
      (∫ s, total S s ∂μ) ≤ K * (Z^(1/(m:ℝ)) * ((R:ℝ)^3 * U)) ∧
      (∫ s, total S s ^ 2 ∂μ) ≤ K * (∫ s, total S s ∂μ) ^ (((m:ℝ)-2)/((m:ℝ)-1)) *
        (Z^(1/(m:ℝ)) * ((R:ℝ)^3 * U)) ^ ((m:ℝ)/((m:ℝ)-1)) := by
  obtain ⟨K,hK,h⟩ := NearLeg.integral_lower (Ω := Site → I) (by omega : 0 < m) hg
  have h₀ : (0:ℝ) < a := by linarith
  let q := a ^ (1/(m:ℝ))
  have hq : 0 < q := Real.rpow_pos_of_pos h₀ _
  let A := (2+K) * q
  let B := ((2+K) * q^m) ^ (1/((m:ℝ)-1))
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  refine ⟨A+B,by positivity,?_⟩
  intro μ _ S R U Z hR hS hU hZ hμ hb hs
  let V := Z^(1/(m:ℝ)) * ((R:ℝ)^3 * U)
  have hV : 0 < V := by positivity
  have hw : NearLeg.MarkedLaw μ (fun x s => (s x : ℝ)) S m R ρ (a * Z * ((R:ℝ)^ρ * U)^m) := by
    refine ⟨fun x _ => measurable_subtypeVal.comp (measurable_pi_apply x),fun x _ s => (s x).2,?_,?_⟩
    · intro x _
      have hle : (∫ s : Site → I, (s x : ℝ)^m ∂μ) ≤ ∫ _s, (1:ℝ) ∂μ :=
        integral_mono_of_nonneg (Eventually.of_forall fun s => pow_nonneg (s x).2.1 _)
          (integrable_const _) (Eventually.of_forall fun s => pow_le_one₀ (s x).2.1 (s x).2.2)
      rw [integral_const,smul_eq_mul,mul_one] at hle
      rw [mul_assoc]
      exact (hle.trans hμ).trans (ha.trans (le_mul_of_one_le_right h₀.le hb))
    · intro l hl hr t ht hp
      have he := hs l hl hr (List.ofFn t) (List.length_ofFn) (fun z hz => by
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
        exact ht i) (List.pairwise_ofFn.mpr fun i j hij => hp hij.ne)
      simp only [List.map_ofFn,List.prod_ofFn,Function.comp_apply] at he
      exact he.trans_eq (by ring)
  have hk (k : ℕ) (hk : k ≤ m) : (∫ s, total S s ^ k ∂μ) ≤ (2+K) * (q * V)^k := by
    refine (h hR hS hU (mul_pos h₀ hZ) hw k hk).trans ?_
    rw [Real.mul_rpow h₀.le hZ.le,mul_assoc]
    exact mul_le_mul_of_nonneg_right (add_le_add_left hμ K) (by positivity)
  have hn : 0 ≤ ∫ s, total S s ∂μ := integral_nonneg (total_nonneg S)
  constructor
  · have h₁ := hk 1 (by omega)
    simp only [pow_one] at h₁
    refine h₁.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB.le) hV.le
  · refine (interpolate (measurable_total S) (total_nonneg S) (total_le S) hm).trans ?_
    have h₃ : (3:ℝ) ≤ m := by exact_mod_cast hm
    have hi : 0 ≤ 1/((m:ℝ)-1) := one_div_nonneg.mpr (by linarith)
    have hx := Real.rpow_le_rpow (integral_nonneg fun s => pow_nonneg (total_nonneg S s) m)
      (hk m le_rfl) hi
    have he : ((2+K) * (q*V)^m) ^ (1/((m:ℝ)-1)) = B * V ^ ((m:ℝ)/((m:ℝ)-1)) := by
      rw [mul_pow,← mul_assoc,Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast V m,
        ← Real.rpow_mul hV.le,mul_one_div]
    rw [he] at hx
    have hy := Real.rpow_nonneg hn (((m:ℝ)-2)/((m:ℝ)-1))
    refine (mul_le_mul_of_nonneg_left hx hy).trans ?_
    rw [mul_left_comm,← mul_assoc B]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) hy)
      (Real.rpow_nonneg hV.le _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Chain
end
