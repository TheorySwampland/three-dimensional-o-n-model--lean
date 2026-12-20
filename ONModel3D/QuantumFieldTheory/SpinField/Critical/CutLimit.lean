module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCharge
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Mixed

/-! Optimize the two source scales and transfer the four-point
estimate to a weak limit. The denominators can vanish. The positive
regularization is removed after applying the exponential bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Cut

open MeasureTheory Filter StatisticalMechanics.PhaseDiagram
open scoped Topology

variable {N : ℕ+} {T : Type} {i j : Fin N}
  {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem optimize_charges {A B w : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s*t*w ≤ Real.exp (2*(s*A+t*B))) :
    w ≤ (4 * Real.exp 2) * (A*B) := by
  have ht : Tendsto (fun ε : ℝ => (ε+A)*(ε+B) * (4 * Real.exp 2))
      (𝓝[>] 0) (𝓝 ((0+A)*(0+B) * (4 * Real.exp 2))) :=
    (by fun_prop : Continuous fun ε : ℝ => (ε+A)*(ε+B) * (4 * Real.exp 2)).continuousWithinAt
  rw [zero_add,zero_add,mul_comm (A*B)] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have he : 0 < ε := hε
  have hp : 0 < ε+A := by positivity
  have hq : 0 < ε+B := by positivity
  have h1 := (inv_mul_le_one₀ hp).mpr (le_add_of_nonneg_left he.le)
  have h2 := (inv_mul_le_one₀ hq).mpr (le_add_of_nonneg_left he.le)
  have hw := (h ((ε+A)⁻¹/2) ((ε+B)⁻¹/2) (by positivity) (by positivity)).trans
    (Real.exp_le_exp.mpr (by linarith : 2*((ε+A)⁻¹/2*A+(ε+B)⁻¹/2*B) ≤ 2))
  have hle : (ε+A)⁻¹ * (ε+B)⁻¹ * w ≤ 4 * Real.exp 2 := by linarith only [hw]
  rw [← mul_inv,inv_mul_le_iff₀ (mul_pos hp hq)] at hle
  exact hle

def FourBound (ν : ProbabilityMeasure (SpinConfiguration N)) (i j : Fin N) : Prop :=
  ∀ x y a b : Site,
    (N:ℝ)^2 * (∫ σ, (fourCharge i j x y a b σ).re ∂ν.toMeasure) ≤
      (4 * Real.exp 2) * ((spinTwoPoint ν (x-a) + spinTwoPoint ν (y-a)) *
        (spinTwoPoint ν (x-b) + spinTwoPoint ν (y-b)))

theorem fourBound_of_period [Fintype T] [AddCommGroup T] {β : ℝ} {π : Site →+ T}
    (h : i ≠ j) (hb : 0 ≤ β) (hp : Charge.HasPairBound (torusLaw N β π) i j) :
    FourBound (torusState N β π) i j := by
  intro x y a b
  let ρ := torusLaw N β π
  let μ := torusState N β π
  let g (u) := spinTwoPoint μ (x-u) + spinTwoPoint μ (y-u)
  have hg := (positive_torus N hb π).twoPoint_nonneg
  have hg' (u) : 0 ≤ g u := add_nonneg (hg _) (hg _)
  have he (u v : Site) : axisPair (torusLaw N β π) i (π u) (π v) = spinTwoPoint μ (v-u) / (N:ℝ) := by
    have hc (w : Site) : Continuous fun σ : SpinConfiguration N => (σ w).val i :=
      (EuclideanSpace.proj i).continuous.comp (continuous_spin N w)
    have ht := (symmetric_torus N β π).coordinate_pair (stationary_torusState N β π) i u v
    rw [torusState,integral_periodLaw π _ (show Continuous fun σ : SpinConfiguration N =>
      (σ u).val i * (σ v).val i from (hc u).mul (hc v))] at ht
    exact ht
  have hw : (∫ σ, (fourCharge i j x y a b σ).re ∂μ.toMeasure) ≤
      (4 * Real.exp 2) * ((g a / (N:ℝ)) * (g b / (N:ℝ))) := by
    refine optimize_charges (div_nonneg (hg' _) (by positivity))
      (div_nonneg (hg' _) (by positivity)) ?_
    intro s t hs ht
    have hu := fourCharge_weighted h hb hp (π x) (π y) (π a) (π b) hs ht
    change s*t*(∫ σ, (fourCharge i j x y a b σ).re ∂(periodLaw π ρ).toMeasure) ≤ _
    rw [integral_periodLaw π ρ (F := fun σ => (fourCharge i j x y a b σ).re)
      (Complex.continuous_re.comp (continuous_fourCharge i j x y a b))]
    simp only [he,← add_div] at hu
    exact hu
  refine (mul_le_mul_of_nonneg_left hw (sq_nonneg (N:ℝ))).trans_eq ?_
  change _ = (4 * Real.exp 2) * (g a * g b)
  field_simp

theorem fourBound_of_tendsto {α : Type} {L : Filter α} [L.NeBot]
    {ρ : α → ProbabilityMeasure (SpinConfiguration N)} (ht : Tendsto ρ L (𝓝 ν))
    (hh : ∀ᶠ k in L, FourBound (ρ k) i j) : FourBound ν i j := by
  intro x y a b
  have hc := Complex.continuous_re.comp (continuous_fourCharge i j x y a b)
  have hm := (ProbabilityMeasure.continuous_integral_continuousMap
    (⟨_,hc⟩ : C(SpinConfiguration N,ℝ))).continuousAt.tendsto.comp ht
  have hg (x : Site) := ((continuous_spinTwoPoint N x).tendsto ν).comp ht
  exact le_of_tendsto_of_tendsto (hm.const_mul ((N:ℝ)^2))
    ((((hg (x-a)).add (hg (y-a))).mul ((hg (x-b)).add (hg (y-b)))).const_mul (4 * Real.exp 2))
    (hh.mono fun k hk => hk x y a b)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Cut
end
