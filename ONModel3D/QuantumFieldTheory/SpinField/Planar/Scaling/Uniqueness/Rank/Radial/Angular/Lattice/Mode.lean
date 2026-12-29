module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Trig
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Frame

/-! Charge reversal and the product formula for the normalized angle probes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

open StatisticalMechanics.PhaseDiagram
open Thermal.Infrared.Replica.Matching (charge)

namespace Lattice.Probe

theorem multiplier_positive (ξ : Probe) (z : Config 2 n) : 0 ≤ ξ.multiplier z :=
  Finset.prod_nonneg fun i _ => ξ.nonneg (z i)

private theorem charge_neg (q : Fin n → Bool) (u : Fin n → Site) :
    charge (fun i => !(q i)) u = (charge q u)⁻¹ := by
  rw [charge,charge,← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases q i <;> simp

theorem signed (ξ : Probe) (q : Fin n → Bool) (z : Config 2 n) :
    ξ.mode (fun i => !(q i)) z = ξ.mode q z := by
  rw [mode,charge_neg,test_inv,mode]

private theorem charge_pair (ξ : Probe) (q : Fin n → Bool) (p : Fin m → Bool)
    (z : Config 2 n) (w : Config 2 m) :
    charge (Fin.append q p) (ξ.site ∘ Fin.append z w) =
      charge q (ξ.site ∘ z) * charge p (ξ.site ∘ w) := by
  simp only [charge,Fin.prod_univ_add,Fin.append_left,Fin.append_right,Function.comp_apply]

theorem times (ξ : Probe) (q : Fin n → Bool) (p : Fin m → Bool)
    (z : Config 2 n) (w : Config 2 m) :
    ξ.mode q z * ξ.mode p w = (1/2:ℝ) • (ξ.mode (Fin.append q p) (Fin.append z w) +
      ξ.mode (Fin.append q (fun i => !(p i))) (Fin.append z w)) := by
  have hm : ξ.multiplier (Fin.append z w) = ξ.multiplier z * ξ.multiplier w := by
    simp only [multiplier,Fin.prod_univ_add,Fin.append_left,Fin.append_right]
  simp only [mode,hm,charge_pair,charge_neg,← div_eq_mul_inv]
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,test_mul,← smul_add,smul_comm]

end Lattice.Probe

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
