module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Weak.Probe

/-! The two coefficients of the first variation are continuously differentiable
for every finite spin measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Weak

open MeasureTheory Elliptic
open Noise (phi)

variable {N : ℕ+} {T I : Type} [Fintype T] (S : Finset T)
  (ν : Measure (I → Spin N)) (ℓ : T → I) (b c d : Fin N) (w : T → ℝ)

omit [Fintype T] in
theorem continuous_axis_apply (i : T) : Continuous fun σ => axis ℓ c σ i :=
  (EuclideanSpace.proj c).continuous.comp (continuous_subtypeVal.comp (continuous_apply (ℓ i)))

omit [Fintype T] in
theorem continuous_axis : Continuous (axis ℓ c) :=
  continuous_pi fun i => continuous_axis_apply ℓ c i

theorem continuous_weighted : Continuous (weighted ℓ b w) :=
  continuous_finsetSum _ fun i _ => (continuous_axis_apply ℓ b i).const_mul _

/-- The density times the two strong transverse factors. -/
def amplitude (i : S) (ξ : S → ℝ) (σ : I → Spin N) :=
  phi S (axis ℓ c σ) ξ * axis ℓ b σ i * weighted ℓ b w σ

theorem probe_amplitude (i : S) : Probe S (axis ℓ c) (amplitude S ℓ b c w i) :=
  ((probe_phi S (continuous_axis ℓ c)).mul (continuous_axis_apply ℓ b i)).mul
    (continuous_weighted ℓ b w)

theorem probe_pair (i j : S) : Probe S (axis ℓ c)
    (fun ξ σ => amplitude S ℓ b c w i ξ σ * axis ℓ d σ i * axis ℓ d σ j) :=
  ((probe_amplitude S ℓ b c w i).mul (continuous_axis_apply ℓ d i)).mul
    (continuous_axis_apply ℓ d j)

variable [Fintype I] [IsFiniteMeasure ν]

theorem A_c1 (i : S) : ContDiff ℝ 1 (A S ν ℓ b c w i) :=
  ((probe_amplitude S ℓ b c w i).integral ν).1

theorem Hstar_c1 (i j : S) : ContDiff ℝ 1 (Hstar S ν ℓ b c d w i j) :=
  ((probe_pair S ℓ b c d w i j).integral ν).1

variable [DecidableEq T]

theorem D_A (i j : S) (ξ : S → ℝ) :
    D j (A S ν ℓ b c w i) ξ =
      -(∫ σ, (ξ j - axis ℓ c σ j) * (phi S (axis ℓ c σ) ξ * axis ℓ b σ i * weighted ℓ b w σ) ∂ν) :=
  (probe_amplitude S ℓ b c w i).D_integral ν j ξ

theorem D_Hstar (i j k : S) (ξ : S → ℝ) :
    D k (Hstar S ν ℓ b c d w i j) ξ =
      -(∫ σ, (ξ k - axis ℓ c σ k) *
        (amplitude S ℓ b c w i ξ σ * axis ℓ d σ i * axis ℓ d σ j) ∂ν) :=
  (probe_pair S ℓ b c d w i j).D_integral ν k ξ

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Weak
end
