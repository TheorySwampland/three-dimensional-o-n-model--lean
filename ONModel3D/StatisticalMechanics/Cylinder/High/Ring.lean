module

public import ONModel3D.StatisticalMechanics.Cylinder.High.Kernel
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold.Diagonal
import Mathlib.Tactic

/-! Disintegrate the periodic model as a cyclic product of field transfer kernels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.High

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N L b d : ℕ+} {β ρ m δ h ε : ℝ}

open Stiffness.Markov (spins)
open LeeYang (partition prior)
open FixedCenter.Large.Cylinder (power square Hermitian)

variable {r : ℕ}
open FixedCenter.Large (action)
open PhaseDiagram (torusEnergy)
open QuantumFieldTheory.SpinField.Critical.Activation (total)

theorem energy_eq (β h : ℝ) (σ : Torus L b d → Spin N) :
    energy N L b d β h σ = ∑ t, (β *
      (⟪(σ t).val, (σ (t+(1,0,0))).val⟫_ℝ +
       ⟪(σ t).val, (σ (t+(0,1,0))).val⟫_ℝ +
       ⟪(σ t).val, (σ (t+(0,0,1))).val⟫_ℝ) + h * (σ t).val 0) := by
  unfold energy field
  rw [spins_eq, action, torusEnergy, total, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  have h₀ : box L b d (Pi.single 0 1) = (1,0,0) := by simp [box]
  have h₁ : box L b d (Pi.single 1 1) = (0,1,0) := by simp [box]
  have h₂ : box L b d (Pi.single 2 1) = (0,0,1) := by simp [box]
  simp only [Fin.sum_univ_three, h₀, h₁, h₂]

theorem step_product (β h : ℝ) (σ : Torus L b d → Spin N) :
    Real.exp (energy N L b d β h σ) =
      ∏ i, step N b d β h (rows σ i, rows σ (i+1)) := by
  simp only [step, ContinuousMap.coe_mk, ← Real.exp_sum, Finset.sum_add_distrib]
  rw [FixedCenter.Large.Fold.sum_half (fun i => inside β h (rows σ i)),
    ← Finset.sum_add_distrib, energy_eq, Fintype.sum_prod_type]
  congr 1
  symm
  refine Fintype.sum_equiv (ZMod.finEquiv L.val).toEquiv _ _ fun i => ?_
  rw [inside, vertical, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [rows, FixedCenter.Large.Fold.finEquiv_add_one, show (ZMod.finEquiv L.val).toEquiv i = ZMod.finEquiv L.val i from rfl,
    Prod.mk_add_mk, add_zero, show ((0,0) : Surface b d) = 0 from rfl]
  ring

theorem integral_rows (F : (Fin L.val → Slice N b d) → ℝ) :
    (∫ σ, F (rows σ) ∂prior (Torus L b d) N) =
      ∫ s, F s ∂Measure.pi (fun _ => law N b d) := by
  let e := (ZMod.finEquiv L.val).toEquiv.prodCongr (Equiv.refl (Surface b d))
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]
  exact (FixedCenter.Large.Cylinder.integral_reindex e (fun σ => (F (Function.curry σ) : ℂ))).trans
    (FixedCenter.Large.Cylinder.integral_curry (fun s => (F s : ℂ)))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.High
end
