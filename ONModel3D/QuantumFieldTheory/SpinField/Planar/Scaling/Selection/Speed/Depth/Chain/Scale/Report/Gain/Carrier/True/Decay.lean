module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Face
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Moment
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Bound
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! All moments of a mixed difference between opposite layers of a box
of cells decay exponentially in the number of cells between them. The
input on the spin system alone is a uniform bound for each moment, no
estimate depends on the width of the cells. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian
open Stress.Fixed.Construction.Mesh.Root
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor Word)
open Block (region)
open scoped Classical ProbabilityTheory
local notation "Ω" => SpinConfiguration 2

/-- Opposite layers of a box of cells which is not longer in the two
other directions have mixed differences with one common moment. -/
@[expose] def Spread (ν : ProbabilityMeasure Ω) (k : ℕ) (C : ℝ) : Prop :=
  ∀ (L : ℕ) (c a b : Site) (j : Fin 3), 2 ≤ b j - a j → (∀ i, b i - a i ≤ b j - a j) →
    (∫ σ, |mixed (region c L (cells a b)) (region c L (slab a b j (a j)))
      (region c L (slab a b j (b j))) σ|^k ∂ν.toMeasure) ≤ C

/-- A complete configuration with the letters of a word on its box. -/
@[expose] def extend {A : Type} [Nonempty A] {N : ℕ} (y : Word A N) (i : Site) : A :=
  if h : i ∈ box N then y ⟨i,h⟩ else Classical.arbitrary A

theorem restrict_extend {A : Type} [Nonempty A] {N : ℕ} (y : Word A N) : (box N).restrict (extend y) = y :=
  funext fun i => dite_eq_left i.property

private theorem power_exp (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B > (0:ℝ), ∀ x : ℝ, 0 ≤ x → (1+x)^m ≤ B * Real.exp (ε*x) := by
  refine ⟨m.factorial * Real.exp ε / ε^m,by positivity,fun x hx => ?_⟩
  have h := Real.pow_div_factorial_le_exp (ε*(1+x)) (by positivity) m
  rw [div_le_iff₀ (by positivity),mul_pow,mul_add,mul_one,Real.exp_add] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [h]

theorem slab_card {a b : Site} {R : ℕ} (hR : ∀ i, b i - a i ≤ R) : ((cells a b).card:ℝ) ≤ (1+(R:ℝ))^3 := by
  have h : (cells a b).card ≤ (R+1)^3 := by
    rw [cells,Fintype.card_piFinset]
    refine (prod_le_prod fun i _ => ?_).trans_eq (by rw [prod_const,card_univ,Fintype.card_fin])
    rw [Int.card_Icc]
    have := hR i
    omega
  calc
    ((cells a b).card:ℝ) ≤ ((R+1)^3 : ℕ) := Nat.cast_le.mpr h
    _ = _ := by push_cast; ring

variable {ν : ProbabilityMeasure Ω}

/-- The spins in the joint sample of letters and posterior spins have the original law. -/
theorem records_spins {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {o : Site} {L N : ℕ} {P : Sensor A o L} {ρ : Measure (Word A N)} [IsProbabilityMeasure ρ]
    (hr : P.Records ν ρ) : (ρ ⊗ₘ P.posterior ν N).map Prod.snd = ν.toMeasure := by
  have : IsProbabilityMeasure ((ρ ⊗ₘ P.posterior ν N).map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  refine Measure.ext fun s hs => ?_
  refine (measureReal_eq_measureReal_iff).mp ?_
  have h := hr.average (F := fun p => s.indicator (fun _ => (1:ℝ)) p.2) (B := 1)
    ⟨(measurable_const.indicator hs).comp measurable_snd,fun p => by
      by_cases hp : p.2 ∈ s <;> simp [hp]⟩
  have h₁ : (∫ p : Word A N × Ω, s.indicator (fun _ => (1:ℝ)) p.2 ∂ρ ⊗ₘ P.posterior ν N) =
      ((ρ ⊗ₘ P.posterior ν N).map Prod.snd).real s := by
    rw [← integral_indicator_one hs]
    exact (integral_map measurable_snd.aemeasurable
      (measurable_one.indicator hs).aestronglyMeasurable).symm
  rw [← h₁,h]
  simp only [integral_const,probReal_univ,one_smul]
  exact integral_indicator_one hs

theorem layer_decay (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ δ > (0:ℝ), ∀ k : ℕ, 0 < k → ∀ C₀, Spread ν (2*k) C₀ → ∀ κ : ℝ, 0 < κ → κ ≤ 1 →
    ∃ C > (0:ℝ), ∃ d > (0:ℝ),
    ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {o : Site} {L N : ℕ} {P : Sensor A o L} {ρ : Measure (Word A N)} [IsProbabilityMeasure ρ],
      Floor P κ → P.Records ν ρ → ∀ (a b : Site) (j : Fin 3) (R : ℕ), b j - a j = R → 2 ≤ R →
      (∀ i, b i - a i ≤ R) → cells a b ⊆ box N →
      (∀ w ∈ cells a b, P.Small N (move w (box R)) δ) →
      let X := fun p : Word A N × Ω => mixedLoad P (extend p.1) (cells a b)
        (slab a b j (a j)) (slab a b j (b j)) p.2
      Integrable (fun p => |X p|^k) (ρ ⊗ₘ P.posterior ν N) ∧
        (∫ p, |X p|^k ∂ρ ⊗ₘ P.posterior ν N) ≤ C * Real.exp (-(d*R)) := by
  obtain ⟨δ,C₁,c,hδ,hC₁,hc,hmean⟩ := mixed_mean hν ht
  refine ⟨δ,hδ,?_⟩
  intro k hk C₀ hS κ hκ hκ'
  let l := |Real.log κ|
  let a₀ := (1+4*l)^(2*k) * (2^(2*k) * (1+|C₀|))
  have hl : 0 ≤ l := abs_nonneg _
  have ha₀ : 0 ≤ a₀ := by positivity
  obtain ⟨B₁,hB₁,hp₁⟩ := power_exp (6*k) (show 0 < c/8 by positivity)
  obtain ⟨B₂,hB₂,hp₂⟩ := power_exp 5 (show 0 < c/4 by positivity)
  let M := 16*C₁*B₂ + Real.exp (13*c)
  have hM : 0 < M := by positivity
  refine ⟨Real.sqrt (M*(a₀*B₁)) + 1,by positivity,c/4,by positivity,?_⟩
  intro A _ _ _ _ o L N P ρ _ hP hr a b j R hR hR₂ hw hN hs X
  let μ := ρ ⊗ₘ P.posterior ν N
  let T := cells a b
  let K := slab a b j (a j)
  let J := slab a b j (b j)
  let Y (p : Word A N × Ω) := mixed (region o L T) (region o L K) (region o L J) p.2
  have hKJ : Disjoint K J := Finset.disjoint_left.mpr fun u hu hv => by
    have h₁ := (mem_filter.mp hu).2
    have h₂ := (mem_filter.mp hv).2
    omega
  have hx (y : Word A N) (σ : Ω) : mixedFree P y T K J σ = mixedLoad P (extend y) T K J σ := by
    have h := mixed_load P (extend y) hN hKJ σ
    rwa [restrict_extend] at h
  have hXm : Measurable X := measurable_from_prod_countable_right fun y => by
    have h : (fun σ => X (y,σ)) = mixedFree P y T K J := funext fun σ => (hx y σ).symm
    rw [h]
    exact measurable_mixedFree P y T K J
  have hcard : (T.card:ℝ) ≤ (1+(R:ℝ))^3 := slab_card hw
  let D := 4*((1+(R:ℝ))^3*l)
  have hD : 0 ≤ D := by positivity
  have hd (p : Word A N × Ω) : |X p - Y p| ≤ D := by
    have h := mixed_letters hκ hP hκ' p.1 (T := T) hKJ p.2
    rw [hx] at h
    exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hl) (by norm_num))
  have he := hS L o a b j (by omega) fun i => (hw i).trans hR.ge
  have hYm : Measurable fun σ => mixed (region o L T) (region o L K) (region o L J) σ :=
    measurable_mixed ..
  obtain ⟨M₁,hM₁⟩ := mixed_bounded (region o L T) (region o L K) (region o L J)
  have he' : (∫ p, |Y p|^(2*k) ∂μ) ≤ C₀ := by
    refine le_trans (le_of_eq ?_) he
    rw [← records_spins (P := P) hr]
    exact (integral_map measurable_snd.aemeasurable (hYm.abs.pow_const _).aestronglyMeasurable).symm
  obtain ⟨hb,hb'⟩ := power_shift hXm (hYm.comp measurable_snd) (fun p => hM₁ p.2) hD hd he'
  obtain ⟨hint,hs'⟩ := moment_small hXm hk hb
  refine ⟨hint,hs'.trans ?_⟩
  have hr₀ : (0:ℝ) ≤ R := Nat.cast_nonneg R
  have h₁ : (∫ p, (1+|X p|)^(2*k) ∂μ) ≤ a₀ * (B₁ * Real.exp (c/8*R)) := by
    refine hb'.trans ?_
    have hD' : (1+D)^(2*k) ≤ (1+4*l)^(2*k) * (1+(R:ℝ))^(6*k) := by
      rw [show 6*k = 3*(2*k) by ring,pow_mul (1+(R:ℝ)) 3,← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      have : (1:ℝ) ≤ (1+(R:ℝ))^3 := one_le_pow₀ (by linarith only [hr₀])
      unfold D
      linarith only [this]
    calc
      _ ≤ (1+4*l)^(2*k) * (1+(R:ℝ))^(6*k) *
          (2^(2*k) * (1+|C₀|)) := mul_le_mul_of_nonneg_right hD' (by positivity)
      _ = a₀ * (1+(R:ℝ))^(6*k) := by
        unfold a₀
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hp₁ R hr₀) ha₀
  have h₂ : (∫ p, min 1 |X p| ∂μ) ≤ M * Real.exp (-(3*c/4*R)) := by
    by_cases hR₁ : 13 ≤ R
    · have hm := hmean hκ hP hr (n := R+3) (by omega) T K J (filter_subset _ _)
        (fun w hw v hv => hs w (filter_subset _ _ hw) v (map_subset_map.mpr
          (Critical.Cut.box_subset (by omega)) hv))
        (fun w hw' u hu hn => by
          change u ∈ move w (box (R+3-4)) at hn
          have hh := (norm_le_pi_norm (u-w) j).trans ((Block.mem_move_box ..).mp hn)
          rw [Pi.sub_apply,(mem_filter.mp hw').2,(mem_filter.mp hu).2,hR] at hh
          have : (R:ℝ) ≤ ((R+3-4 : ℕ):ℝ) := by simpa using hh
          have := Nat.cast_le.mp this
          omega)
      simp only [hx] at hm
      refine (show (∫ p, min 1 |X p| ∂μ) ≤ _ from hm).trans ?_
      have hk₁ : (K.card:ℝ) ≤ (1+(R:ℝ))^3 :=
        (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans hcard
      have hk₂ : (1+((R+3 : ℕ):ℝ))^2 ≤ 16*(1+(R:ℝ))^2 := by
        push_cast
        nlinarith only [hr₀]
      have hk₃ : Real.exp (-(c*((R+3 : ℕ):ℝ))) ≤ Real.exp (-(c*R)) := by
        refine Real.exp_le_exp.mpr ?_
        push_cast
        linarith only [hc]
      calc
        _ ≤ (1+(R:ℝ))^3 * (C₁ * (16*(1+(R:ℝ))^2) * Real.exp (-(c*R))) := by gcongr
        _ = 16*C₁ * (1+(R:ℝ))^5 * Real.exp (-(c*R)) := by ring
        _ ≤ 16*C₁ * (B₂ * Real.exp (c/4*R)) * Real.exp (-(c*R)) := by
          gcongr
          exact hp₂ R hr₀
        _ = 16*C₁*B₂ * Real.exp (-(3*c/4*R)) := by
          rw [show -(3*c/4*(R:ℝ)) = c/4*R + -(c*R) by ring,Real.exp_add]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.exp_pos _).le)
          (Real.exp_pos _).le
    · have h₃ : (∫ p, min 1 |X p| ∂μ) ≤ 1 := by
        refine (integral_mono_of_nonneg (.of_forall fun p => le_min zero_le_one (abs_nonneg _))
          (integrable_const 1) (.of_forall fun p => min_le_left _ _)).trans_eq ?_
        rw [integral_const,probReal_univ,one_smul]
      have h₄ : 1 ≤ Real.exp (13*c) * Real.exp (-(3*c/4*R)) := by
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        have : (R:ℝ) ≤ 13 := by exact_mod_cast (show R ≤ 13 by omega)
        nlinarith only [this,hc,hr₀]
      refine h₃.trans (h₄.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le))
      exact le_add_of_nonneg_left (by positivity)
  rw [← Real.sqrt_mul (integral_nonneg fun p => le_min zero_le_one (abs_nonneg _))]
  have h₅ : (∫ p, min 1 |X p| ∂μ) * (∫ p, (1+|X p|)^(2*k) ∂μ) ≤
      M*(a₀*B₁) * Real.exp (-(c/4*R))^2 := by
    refine (mul_le_mul h₂ h₁ (integral_nonneg fun p => by positivity) (by positivity)).trans ?_
    have h₆ : Real.exp (-(3*c/4*R)) * Real.exp (c/8*R) ≤ Real.exp (-(c/4*R))^2 := by
      rw [← Real.exp_add,← Real.exp_natCast_mul]
      refine Real.exp_le_exp.mpr ?_
      push_cast
      nlinarith only [mul_nonneg hc.le hr₀]
    calc
      _ = M*(a₀*B₁) * (Real.exp (-(3*c/4*R)) * Real.exp (c/8*R)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₆ (by positivity)
  refine (Real.sqrt_le_sqrt h₅).trans ?_
  rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
