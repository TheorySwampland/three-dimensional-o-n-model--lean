module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Tilted.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood.Mass
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Label.Support

/-! Mark whole lattice edges after sampling the conserved terminal arrows, then replace just the marked data. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Resample

open Finset MeasureTheory PhaseDiagram Moderate LeeYang
open Four.Stream
open Large.Plane (localRatio)
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ B : ℝ}

open Five.Angular (Flow)
open Leaf (Side)
open scoped ENNReal

variable [Fintype V] [Fintype E] [DecidableEq E]
variable {C K R a b : ℝ} (G : Graph N V E) (t : E → ℝ)

def arrow (Δ : ℝ) (ω : World N V E m) (n : Flow (Side E)) :=
  Likelihood.mass G Δ t n ω / Tilted.weight G t Δ ω

def select (Δ C K R : ℝ) (ω : World N V E m) (I : Finset E) :=
  ∑' n, arrow G t Δ ω n * Label.prob C K R n ω I

def reject (Δ C K R : ℝ) (e : E) (ω : World N V E m) :=
  ∑' n, arrow G t Δ ω n * (1 - Label.keep C K R n ω e)

def joint (m : ℕ) (Δ C K R : ℝ) :=
  Reload.joint G m Δ C R (select G t Δ C K R) (Tilted.density G t Δ)

def law [DecidableEq V] (m : ℕ) (Δ C K R : ℝ) :=
  Reload.law G m Δ C R (select G t Δ C K R) (Tilted.density G t Δ)

/-- All conditions used for the two probability laws. -/
structure Valid (G : Graph N V E) (t : E → ℝ) (m : ℕ) (Δ C R : ℝ) : Prop where
  field : ∀ e, |2*t e| ≤ 1
  size : 0 < Δ
  short : Endpoint.cost 1 * (m*Δ) ≤ 1/(16*G.β)
  center : 1 ≤ C
  radius : 0 < R
  cutoff : 1/2 ≤ Clip.κ m Δ R

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Resample
end
