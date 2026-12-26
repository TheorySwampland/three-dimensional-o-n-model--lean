module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood.Path
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood.Mass

/-! A local comparison of two finite records of the retained sample.
The terminal amplitude and the radius history will be changed separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Keep

open Finset MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side)
open Five.Angular (Flow)
open scoped Classical

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ b C δ : ℝ}

def A : ℝ := Real.exp 30000 ^ 12

theorem A_pos : 0 < A := by unfold A; positivity

structure Scale (m : ℕ) (Δ b C δ : ℝ) : Prop where
  step : 0 < Δ
  horizon : (m:ℝ)*Δ ≤ b
  large : 1 ≤ C
  small : b*C^8 ≤ 1/256
  pos : 0 < δ
  half : δ ≤ 1/2
  budget : δ*C^2 ≤ 1

structure Row (m : ℕ) where
  α : ℝ
  T : Fin m → ℝ

def Valid (P : Side E → Row m) : Prop := ∀ i, 0 ≤ (P i).α ∧ 0 ≤ (P i).T

structure Change (b C δ : ℝ) (M : ℕ) (x y : Row m) : Prop where
  count : (M:ℝ) ≤ C^2
  upper : x.α ≤ C
  upper' : y.α ≤ C
  drift : |x.α - y.α| ≤ 16
  keep : √(1-δ) * x.α ≤ y.α
  safe : Likelihood.safe x.T
  safe' : Likelihood.safe y.T
  distance : ∀ j, |x.T j - y.T j| ≤ 16*b

def terminal (P Q : Side E → Row m) (i : Side E) := (P i).α * Polar.last (Q i).T
def rate (Δ : ℝ) (P : Side E → Row m) (a : Side E × Fin m) := Polar.rate Δ (P a.1).T a.2

def record (G : Graph N V E) (Δ : ℝ) (x : World N V E m) (i : Side E) : Row m :=
  ⟨G.amp x.1 true i, Likelihood.radii (G.path Δ x) i⟩

variable [Fintype V] [Fintype E]

def value (u v : E → V) (t : E → ℝ) (n : Flow (Side E))
    (k : Side E → ℝ) (c : Side E × Fin m → ℝ) :=
  Chain.normal u v k c t n / Chain.partition u v k c 0

def density (u v : E → V) (t : E → ℝ) (n : Flow (Side E)) (Δ : ℝ)
    (P : Side E → Row m) :=
  value u v t n (terminal P P) (rate Δ P)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Keep
end
