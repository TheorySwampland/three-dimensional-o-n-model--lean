module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Price.Mixture
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Price.Jensen
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Chance.Definition
import Mathlib.Tactic

/-! Quantities for one forced pair. The coefficients may be signed on spin
configurations. Only the Gaussian averages have prescribed signs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Price

open MeasureTheory Noise

variable {T Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {S R : Finset T}
  {Y : Ω → T → ℝ} {B G D F : Ω → ℝ} {d : T → Ω → ℝ} {C L p h t : ℝ}

open Chance (selected both source)

def target (t L : ℝ) (G D : Ω → ℝ) (σ : Ω) := 3*G σ + L*t*D σ

def integrand (S : Finset T) (ν : Measure Ω) (Y : Ω → T → ℝ) (t : ℝ)
    (B F : Ω → ℝ) (i j : S) (x : S → ℝ) : ℝ :=
  Real.exp (2 * |x i| + 2 * |x j|) * J t (mix S ν Y B x) (mix S ν Y F x)

variable [Fintype T]

def raw (h t : ℝ) (d : T → Ω → ℝ) (ω : T → Bool) (σ : Ω) :=
  ∑ k, source h t ω k * d k σ

def price [DecidableEq T] (ν : Measure Ω) (Y : Ω → T → ℝ) (h t : ℝ) (B : Ω → ℝ)
    (d : T → Ω → ℝ) (ω : T → Bool) (i j : T) : ℝ :=
  if e : i ∈ selected ω ∧ j ∈ selected ω then
    ∫ x, integrand (selected ω) ν Y t B (raw h t d ω) ⟨i,e.1⟩ ⟨j,e.2⟩ x
  else 0

variable [TopologicalSpace Ω]

structure Input (ν : Measure Ω) (Y : Ω → T → ℝ) (h : ℝ)
    (B G D : Ω → ℝ) (d : T → Ω → ℝ) : Prop where
  signal : Continuous Y
  unit : ∀ σ k, |Y σ k| ≤ 1
  contB : Continuous B
  contG : Continuous G
  contD : Continuous D
  cont : ∀ k, Continuous (d k)
  posB : ∀ σ, 0 ≤ B σ
  posG : ∀ σ, 0 ≤ G σ
  posD : ∀ σ, 0 ≤ D σ
  lower : ∀ S x k, 0 ≤ mix S ν Y (d k) x
  upper : ∀ S x k, mix S ν Y (d k) x ≤ mix S ν Y D x
  sum : ∀ S x, h * ∑ k, mix S ν Y (d k) x ≤ mix S ν Y G x

structure Refines (ν : Measure Ω) (Y : Ω → T → ℝ)
    (B : Ω → ℝ) (b : (T → Bool) → Ω → ℝ) : Prop where
  cont : ∀ ω, Continuous (b ω)
  pos : ∀ ω σ, 0 ≤ b ω σ
  agree : ∀ ω x, mix (selected ω) ν Y B x = mix (selected ω) ν Y (b ω) x

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Price
end
