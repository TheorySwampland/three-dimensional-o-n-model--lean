module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Finish
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Next
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Exit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Append
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Moment
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.MeasureTheory.Measure.Prod

/-! The height variable is sampled independently of the completed trial
table, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Scale

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Scale

section

variable {β : ℝ} {T : ℕ}

open Filter NonGaussian Threshold

variable {ν : State} {α C L F : ℝ} {B R j : ℕ}

theorem Selected.compare (s : Selected ν α C L R j) (hν : Row β ν)
    (hr : B ≤ R) (hb : boxSum ν R ≤ F * boxSum ν B) :
    precision α ν R (2^j) / boxSum ν R ≤ 2 * C^2 * (L / boxSum ν B) ∧
    L / boxSum ν B ≤ F * (precision α ν R (2^j) / boxSum ν R) := by
  have hx := hν.boxSum_pos B
  have hy := hν.boxSum_pos R
  have hp : 0 ≤ L := zero_le_two.trans s.large
  constructor
  · rw [← mul_div_assoc]
    exact div_le_div₀ (by positivity) s.price hx (hν.boxSum_mono hr)
  · rw [← mul_div_assoc,div_le_div_iff₀ hx hy]
    exact (mul_le_mul s.reached hb hy.le (hp.trans s.reached)).trans_eq (by ring)

/-- Select a dyadic shell in each row after choosing the same thresholds. -/
theorem Growth.interval (ha : 0 < α) (C : ℝ) (p : ℕ) :
    ∃ l : ℕ, ∀ᶠ u : ℝ in atTop, ∀ᶠ B : ℕ in atTop,
      ∀ (β : ℝ) (ν : State) (R : ℕ), Growth β ν α C R → B ≤ R →
      ∀ L : ℝ, u ≤ L → L ≤ u^3 →
        ∃ j, Selected ν α C L R j ∧ ratio R j ≤ u^l ∧ ratio R j ^ p ≤ B := by
  obtain ⟨l,hl⟩ := exists_nat_ge (4/α)
  obtain ⟨v,hv⟩ := eventually_atTop.mp (Growth.select ha C)
  refine ⟨l,?_⟩
  filter_upwards [eventually_ge_atTop v,eventually_ge_atTop 1,eventually_ge_atTop (2*C^2)]
    with u hu h₁ h₂
  filter_upwards [eventually_ge_atTop 1,tendsto_natCast_atTop_atTop.eventually
    ((tendsto_rpow_atTop ha).eventually_ge_atTop (C * u^3)),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((u^l)^p)] with B hb hc ht β ν R a hr L hL hl'
  have hx := (mul_le_mul_of_nonneg_left hl' a.constant_pos.le).trans
    (hc.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hr) a.pos.le))
  obtain ⟨j,hj⟩ := hv L (hu.trans hL) β ν R a R (hb.trans hr) le_rfl hx
  have hp := zero_lt_one.trans hj.one
  have hz := zero_le_one.trans h₁
  have hN : ratio R j ≤ u^l := by
    apply (Real.rpow_le_rpow_iff hp.le (by positivity) a.pos).mp
    refine hj.upper.trans ((mul_le_mul h₂ hl' (zero_le_two.trans hj.large) hz).trans ?_)
    rw [← pow_succ',← Real.rpow_natCast_mul hz,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h₁
      (by push_cast; exact (div_le_iff₀ a.pos).mp hl)
  exact ⟨j,hj,hN,(pow_le_pow_left₀ hp.le hN p).trans ht⟩

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Scale
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid.MagneticPrice

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Grid
open Scaling.Equator.Window.Ramp.Budget.Plan.Grid.MagneticPrice

section

variable {β : ℝ} {T : ℕ}

open Finset StatisticalMechanics MeasureTheory Scale
open Trial.Magnetic (Tag)

variable {ν : State} {R : ℕ} {N : ℝ} {t : Grid β ν R N} {U V : Finset Site}
    {F : Finset Trial.Magnetic.Tag → ℝ} {E A : ℝ} (p : t.MagneticPrice U V F E A)

include p

theorem suffix {S T : Finset ↥(t.B U)} (hst : Disjoint S T) :
    t.readPrice U F (S ∪ T) ≤ t.readPrice U F S + (T.card:ℝ) * E +
      512000 * A * ∑ i ∈ Icc 1 T.card, (i:ℝ)⁻¹ * factor ν R t.r N t.α t.J t.f := by
  induction T using Finset.strongInductionOn generalizing S with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl | ht
    · simp
    obtain ⟨b,hb,hcost⟩ := p.choose hst ht
    have hd : Disjoint (insert b S) (T.erase b) :=
      disjoint_insert_left.mpr ⟨notMem_erase _ _,hst.mono_right (erase_subset _ _)⟩
    have hu : insert b S ∪ T.erase b = S ∪ T := by
      ext x
      by_cases he : x = b
      · simp [he,hb]
      · simp [he]
    have hi := ih _ (erase_ssubset hb) hd
    rw [hu] at hi
    rw [← card_erase_add_one hb,sum_Icc_succ_top (by omega : 1 ≤ (T.erase b).card + 1)]
    rw [← card_erase_add_one hb] at hcost
    push_cast at hcost ⊢
    linarith only [hi,hcost]

theorem completed {c : Site} (hu : U ⊆ move c (box (2*R))) (hn : 343 ≤ N) :
    (∫ ω, ∫ z, F (t.complete U ω z) ∂t.exits U ∂(t.law U).toMeasure) ≤
      F ∅ + (t.B U).card * E +
        512000 * A * ((1 + 18/epsilon t.α) * t.J * t.C * N^(-epsilon t.α/2)) := by
  have hh := p.suffix (S := ∅) (T := univ) (by simp)
  have he : t.readPrice U F ∅ = F ∅ := by simp [readPrice,record]
  rw [empty_union,he,card_univ,Fintype.card_coe] at hh
  exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (t.resolution.permutation t.stop t.ratio (t.block_cube hu hn))
    (mul_nonneg (by norm_num) p.constant)))

end

section

variable {β : ℝ} {T : ℕ}

open Finset StatisticalMechanics MeasureTheory Scale
open Trial.Magnetic (Tag)
open scoped ENNReal

variable {ν : State} {R : ℕ} {N : ℝ} {t : Grid β ν R N} {U V : Finset Site}
    {F : Finset Trial.Magnetic.Tag → ℝ} {E A : ℝ} (p : t.MagneticPrice U V F E A)
    {c : Site}

include p

theorem completed_nonnegative (hu : U ⊆ move c (box (2*R))) (hn : 343 ≤ N)
    (hp : ∀ L, Inside V L → 0 ≤ F L) :
    (∫⁻ ω, ∫⁻ z, ENNReal.ofReal (F (t.complete U ω z)) ∂t.exits U ∂(t.law U).toMeasure) ≤
      ENNReal.ofReal (F ∅ + (t.B U).card * E +
        512000 * A * ((1 + 18/epsilon t.α) * t.J * t.C * N^(-epsilon t.α/2))) := by
  have hl (ω : t.Ω U) (z : t.Stops U) : 0 ≤ F (t.complete U ω z) :=
    hp _ (p.record_inside ω z univ)
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (p.completed hu hn))
  rw [ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
    (ae_of_all _ fun ω => integral_nonneg (hl ω))]
  exact lintegral_congr (fun ω =>
    (ofReal_integral_eq_lintegral_ofReal Integrable.of_finite (ae_of_all _ (hl ω))).symm)

theorem completed_height (hu : U ⊆ move c (box (2*R))) (hn : 343 ≤ N)
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (G : X → Finset Trial.Magnetic.Tag → ℝ≥0∞) (hm : ∀ L, Inside V L → Measurable fun x => G x L)
    (hp : ∀ L, Inside V L → 0 ≤ F L)
    (hg : ∀ L, Inside V L → (∫⁻ x, G x L ∂μ) ≤ ENNReal.ofReal (F L)) :
    (∫⁻ x, ∫⁻ ω, ∫⁻ z, G x (t.complete U ω z) ∂t.exits U ∂(t.law U).toMeasure ∂μ) ≤
      ENNReal.ofReal (F ∅ + (t.B U).card * E +
        512000 * A * ((1 + 18/epsilon t.α) * t.J * t.C * N^(-epsilon t.α/2))) := by
  have hm₁ (ω : t.Ω U) : Measurable (Function.uncurry
      fun x z => G x (t.complete U ω z)) :=
    measurable_from_prod_countable_left fun z => hm _ (p.record_inside ω z univ)
  have hm₂ : Measurable (Function.uncurry fun x ω =>
      ∫⁻ z, G x (t.complete U ω z) ∂t.exits U) :=
    measurable_from_prod_countable_left fun ω => (hm₁ ω).lintegral_prod_right
  refine le_trans ?_ (p.completed_nonnegative hu hn hp)
  rw [lintegral_lintegral_swap hm₂.aemeasurable]
  apply lintegral_mono
  intro ω
  dsimp only
  rw [lintegral_lintegral_swap (hm₁ ω).aemeasurable]
  exact lintegral_mono fun z => hg _ (p.record_inside ω z univ)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid.MagneticPrice
end
