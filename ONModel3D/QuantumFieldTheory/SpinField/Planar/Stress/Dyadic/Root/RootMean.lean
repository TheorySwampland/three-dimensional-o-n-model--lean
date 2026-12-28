module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.FarMean

/-! The cost at a marked root of changing both the observation window
and the diameter threshold of the chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open Posterior

namespace Trim

variable {I J Ω : Type} [Fintype I] [Fintype J] [MeasurableSpace Ω]
    {T : Ω → Grid.Table I} {U : Ω → Grid.Table J} {ν : Grid.Law} {e : J ↪ I}
    {c B E F L M : ℝ}

def rootPrice (I J : Type) [Fintype I] [Fintype J] (c B L M E F : ℝ) : ℝ :=
  4096 * M ^ 3 * ((Chain.tupleCount I 2 + Chain.tupleCount I 3) * meanPrice I I c B F) +
    4096 * L ^ 3 * ((Chain.tupleCount J 2 + Chain.tupleCount J 3) * meanPrice I J c B E)

theorem root_mean (π : Measure Ω) [IsProbabilityMeasure π] (p : Part)
    (h : ∀ ω, Trim (T ω) (U ω) e L)
    (hT : Grid.MeasurablePlan M T) (hU : Grid.MeasurablePlan L U)
    (hc : 0 < c) (hB : 1 ≤ B)
    (hS : ∀ ω u, Controlled ν c B ((T ω).signal u))
    (hV : ∀ ω i b a, Controlled ν c B ((T ω).velocity i b a))
    (hz : ∀ ω, (T ω).pos (T ω).root = 0) (hL : 1 ≤ L) (hle : L ≤ M)
    (hs₂ : MeanClose π T U e ν L 2 E) (hs₃ : MeanClose π T U e ν L 3 E)
    (hl₂ : MeanFar π T ν L 2 F) (hl₃ : MeanFar π T ν L 3 F) :
    (∫ ω, ∫ σ, |Grid.root ν M p (T ω) σ - Grid.root ν L p (U ω) σ|
      ∂ν.toMeasure ∂π) ≤ rootPrice I J c B L M E F := by
  have hv (n : ℕ) (i : Fin n → J) (b : Fin n → Axis) :=
    (variation_test ν e hT hU i b).integrable π
  obtain ⟨hi,hi'⟩ := hs₂.cost hU hc hB (hv 2)
  obtain ⟨hj,hj'⟩ := hs₃.cost hU hc hB (hv 3)
  obtain ⟨A,ha,hk,hk'⟩ := hl₂.prices hT hc hB hS hV
  obtain ⟨D,hd,hl,hl'⟩ := hl₃.prices hT hc hB hS hV
  have hm := hL.trans hle
  have h₁ := (hk.add hl).const_mul (4096 * M ^ 3)
  have h₂ := (hi.add hj).const_mul (4096 * L ^ 3)
  refine (integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _)
    (h₁.add h₂) ?_).trans ?_
  · filter_upwards with ω
    have ht := table_integrable hc hB (hS ω) (hV ω)
    have hu := table_integrable hc hB ((h ω).retain_signal (hS ω))
      ((h ω).retain_velocity (hV ω))
    have hx := ht.root M p
    have hy := ht.root L p
    have hz' := hu.root L p
    refine (integral_mono (hx.sub hz').abs ((hx.sub hy).abs.add (hy.sub hz').abs) ?_).trans ?_
    · intro σ
      exact abs_sub_le _ _ _
    rw [integral_add' (hx.sub hy).abs (hy.sub hz').abs]
    exact add_le_add (long_point p ht (hz ω) hm hle (ha ω) (hd ω))
      ((h ω).short_point p hc hB (hS ω) (hV ω) (hz ω) hL)
  rw [integral_add' h₁ h₂,integral_const_mul,integral_const_mul,integral_add' hk hl,
    integral_add' hi hj,rootPrice,add_mul,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add hk' hl') (by positivity))
    (mul_le_mul_of_nonneg_left (add_le_add hi' hj') (by positivity))

end Trim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
