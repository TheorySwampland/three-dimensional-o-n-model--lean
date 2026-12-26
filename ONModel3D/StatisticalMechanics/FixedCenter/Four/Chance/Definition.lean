module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance.Chance

/-! Independent Bernoulli records and the positive part of an excess
source in anisotropy/modulus.md (4), (7) and (8). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Chance

open Finset Moderate
variable {T : Type} [Fintype T] [DecidableEq T] {p h t D L : ℝ}

def selected (ω : T → Bool) : Finset T := univ.filter fun i => ω i = true
def vacant (ω : T → Bool) : Finset T := univ.filter fun i => ω i = false
def force (ω : T → Bool) (i : T) := Function.update ω i true
def both (ω : T → Bool) (i j : T) := force (force ω i) j
def source (h t : ℝ) (ω : T → Bool) (k : T) := h + if ω k then t else 0
def excess (h t L D : ℝ) (d : T → ℝ) (ω : T → Bool) :=
  max ((∑ k, source h t ω k * d k) - (3*h*(∑ k, d k) + L*t*D)) 0

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Chance
end
