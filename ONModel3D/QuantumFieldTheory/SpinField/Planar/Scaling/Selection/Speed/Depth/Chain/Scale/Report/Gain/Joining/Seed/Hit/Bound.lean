module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Hit.Average
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Pay for true-angle hits by twice the expected cost of a comparison
on pairs of samples with common local data. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Hit

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory
open Shield.Frontier (Bounded Reads)
open Shield.Raw (Reading)
local notation "Check" => Stress.Fixed.Gap.Report.Test

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {g : X → Y} {d a : Y → Y} {V : Reading Y} {P : Kernel Y Y} [IsMarkovKernel P]
    {K : Kernel X X} [IsMarkovKernel K] {Z : X → ℝ} {B : ℝ}

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem pair {ρ τ : Measure X} [IsProbabilityMeasure ρ] [IsProbabilityMeasure τ]
    {F : X → ℝ} (hf : Check F 1) (hz : Check Z B)
    (he : ∀ᵐ x ∂ρ, ∀ᵐ y ∂τ, F x - F y ≤ Z x + Z y) :
    (∫ x, F x ∂ρ) - (∫ x, F x ∂τ) ≤ (∫ x, Z x ∂ρ) + ∫ x, Z x ∂τ := by
  have h : ∀ᵐ x ∂ρ, F x - (∫ y, F y ∂τ) ≤ Z x + ∫ y, Z y ∂τ := by
    filter_upwards [he] with x hx
    have hl := integral_mono_ae ((integrable_const (F x)).sub (hf.integrable τ))
      ((integrable_const (Z x)).add (hz.integrable τ)) hx
    simpa only [Pi.sub_apply,Pi.add_apply,integral_sub (integrable_const _) (hf.integrable τ),
      integral_add (integrable_const _) (hz.integrable τ),integral_const,probReal_univ,one_smul] using hl
  have hu := integral_mono_ae ((hf.integrable ρ).sub (integrable_const _))
    ((hz.integrable ρ).add (integrable_const _)) h
  simpa only [Pi.sub_apply,Pi.add_apply,integral_sub (hf.integrable ρ) (integrable_const _),
    integral_add (hz.integrable ρ) (integrable_const _),integral_const,probReal_univ,one_smul] using hu

def Cost (g : X → Y) (d : Y → Y) (V : Reading Y) (K : Kernel X X) (Z : X → ℝ) :=
  ∀ x x', d (g x) = d (g x') → ∀ f, Bounded f → Reads V.view f →
    (∫ q, f (g q) ∂K x) - (∫ q, f (g q) ∂K x') ≤ Z x + Z x'

variable {D : Y → Y} {Q : Kernel Y Y} [IsMarkovKernel Q]
    [MeasurableSpace.CountableOrCountablyGenerated Y Y] {θ : ℝ}

theorem bound (hg : Measurable g) (ha : Measurable a) (he : μ.map (a ∘ g) = ν.map a)
    (hf' : ∀ y, V.view (a y) = V.view y)
    (hk : K ∘ₘ μ = μ) (hθ : 0 < θ) (hz : Check Z B)
    (hc : Cost g d V K Z) (hdD : ∀ x y, D x = D y → d x = d y)
    [StandardBorelSpace X] [Nonempty X] [MeasurableEq Y]
    (hd : Measurable d) (hd' : ∀ y, d (a y) = d y) (hdd : ∀ y, d (d y) = d y)
    (hp : P ∘ₘ ν = ν) (hs : ∀ y, ∀ᵐ z ∂P y, d z = d y) (hr : ∀ y, P (d y) = P y)
    (ht : ∀ x, ∀ᵐ z ∂K x, d (g z) = d (g x))
    (hD : Measurable D) (hD' : ∀ y, D (a y) = D y) (hDD : ∀ y, D (D y) = D y)
    (hq : Q ∘ₘ ν = ν) (hu : ∀ y, ∀ᵐ z ∂Q y, D z = D y) (hv : ∀ y, Q (D y) = Q y)
    (hw : ∀ x, ∀ᵐ z ∂K x, D (g z) = D (g x)) :
    (∫ y, V.hit Q P θ y ∂ν) ≤ 8/θ * ∫ x, Z x ∂μ := by
  obtain ⟨L,hL,hl,el⟩ := average hg ha he hd hd' hf' hdd hp hs hr hk ht hz
  obtain ⟨M,hM,hm,em⟩ := average hg ha he hD hD' hf' hDD hq hu hv hk hw hz
  have hit : Bounded (V.hit Q P θ) := V.bounded_hit
  have hh : (∫ y, θ/4 * V.hit Q P θ y ∂ν) ≤
      ∫ y, (∫ x, Z x ∂M y) + ∫ x, Z x ∂L y ∂ν := by
    refine integral_mono_ae ((hit.integrable _).const_mul _)
      (((hz.averaged M).integrable _).add ((hz.averaged L).integrable _)) ?_
    filter_upwards [hm.fixed,hl.fixed,hm.exact_mean,hl.exact_mean] with y h₁ h₂ h₃ h₄
    obtain ⟨f,hf,hread,hwit⟩ := V.witness (μ := Q y) (ν := P y)
    have htest : Check f 1 := ⟨hf.measurable,fun z => by
      rw [abs_of_nonneg (hf.lower z)]; exact hf.upper z⟩
    have hb : θ/4 * V.hit Q P θ y ≤ V.distance (Q y) (P y) := by
      unfold Reading.hit
      split
      · next h => rwa [mul_one]
      rw [mul_zero]
      unfold Reading.distance
      exact div_nonneg tvDist_nonneg zero_le_two
    rw [hwit,h₃ _ hf hread,h₄ _ hf hread] at hb
    exact hb.trans (pair ((htest.comp hg).averaged K) hz
      (h₁.mono fun x hx => h₂.mono fun x' hx' =>
        hc x x' ((hdD _ _ hx).trans hx'.symm) f hf hread))
  rw [integral_const_mul,integral_add ((hz.averaged M).integrable _)
    ((hz.averaged L).integrable _),em,el] at hh
  rw [div_mul_eq_mul_div,le_div_iff₀ hθ]
  linarith only [hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Hit
end
