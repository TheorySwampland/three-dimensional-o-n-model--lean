module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice.Probe

/-! Finite real combinations of reflected probes depend only on
negative-time spins and have the corresponding Gram limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation StatisticalMechanics PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology InnerProductSpace

local notation "Ω" => SpinConfiguration 2
local notation "θ" => axisReflection 0 0

def lift (c : Probe →₀ ℝ) : Probe →₀ ℂ :=
  ∑ p ∈ c.support, Finsupp.single p (c p : ℂ)

def polynomial (a z : Spacing) (c : Probe →₀ ℝ) (σ : Ω) : ℝ :=
  ∑ p ∈ c.support, c p * value a z p (σ ∘ θ)

private theorem reflect_continuous : Continuous (fun σ : Ω => σ ∘ θ) :=
  continuous_pi fun x => continuous_apply (θ x)

theorem continuous_polynomial (a z : Spacing) (c : Probe →₀ ℝ) :
    Continuous (polynomial a z c) :=
  continuous_finsetSum _ fun p _ =>
    continuous_const.mul ((continuous_value a z p).comp reflect_continuous)

theorem polynomial_negative {a : ℕ → Spacing} (z : ℕ → Spacing) (c : Probe →₀ ℝ)
    (ha : Vanishing a) :
    ∀ᶠ n in atTop, Continuous (polynomial (a n) (z n) c) ∧
      ∃ T : Finset Site, (∀ x ∈ T, x 0 < 0) ∧
        DependsOn (polynomial (a n) (z n) c) (T : Set Site) := by
  classical
  filter_upwards [(eventually_all_finset c.support).mpr fun p _ => eventually_local z p ha]
    with n hn
  choose! A hA hdep using hn
  let T : Finset Site := (c.support.biUnion A).image θ
  refine ⟨continuous_polynomial _ _ _, T, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨p, hp, hy⟩ := Finset.mem_biUnion.mp hy
    have h := hA p hp hy
    change 0 < y 0 at h
    simpa only [axisReflection, Function.update_self, zero_sub] using neg_neg_of_pos h
  · intro σ τ he
    refine Finset.sum_congr rfl fun p hp => congrArg (fun v : ℝ => c p * v) (hdep p hp ?_)
    intro y hy
    exact he (θ y) (Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨p, hp, hy⟩))

theorem polynomial_limit {S : LatticeFamily} {Q : FieldLaw 2} {a z : ℕ → Spacing}
    {b : ℕ → Length.Band} (h : Realization S b a z Q) (hS : IsRawField S)
    (B : Scalar.Reflection Q) (c : Probe →₀ ℝ) (p : Probe) :
    Tendsto (fun n => (↑(∫ σ, polynomial (a n) (z n) c σ * value (a n) (z n) p σ
      ∂(XY.freeState (b n)).toMeasure : ℝ) : ℂ))
      atTop (𝓝 ⟪Finsupp.linearCombination ℂ B.vector (lift c), B.vector p⟫_ℂ) := by
  simp only [lift, map_sum, Finsupp.linearCombination_single, sum_inner,
    inner_smul_left, Complex.conj_ofReal]
  refine (tendsto_finsetSum c.support fun q _ => (gram h hS B q p).const_mul (c q : ℂ)).congr
    fun n => ?_
  have hi (q : Probe) : Integrable (fun σ => c q * (value (a n) (z n) q (σ ∘ θ) *
      value (a n) (z n) p σ)) (XY.freeState (b n)).toMeasure :=
    (continuous_const.mul (((continuous_value _ _ q).comp reflect_continuous).mul
      (continuous_value _ _ p))).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [polynomial, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun q _ => hi q)]
  simp only [integral_const_mul, Complex.ofReal_sum, Complex.ofReal_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice
end
