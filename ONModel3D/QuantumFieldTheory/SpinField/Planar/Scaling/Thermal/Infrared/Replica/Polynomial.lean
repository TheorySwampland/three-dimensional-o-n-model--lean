module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Polynomial.Expansion
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Passage
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Exchange.Local
import Mathlib.Tactic.FunProp

/-! Pass the two-copy determinant polynomial through the common free-box
limit. Every character in the finite test keeps its multiplicity and
its sign when the supporting sites are relabelled. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Filter
open XY NonGaussian NonGaussian.Bridge.Arm
open scoped Topology

variable {ν : Collision.State} {β : ℝ} {I : Type} [Fintype I]

private def coefficient (hβ : 0 ≤ β) (Λ : Finset Site) (p : XY.Charge Site) : ℝ :=
  if h : (0 : Site) ∈ Λ then
    fourier (Bridge.freeGraph hβ Λ).charge (Bridge.freeGraph hβ Λ).coupling
      (relabel (retract h) p)
  else 0

private theorem convergence (hβ : 0 ≤ β) :
    Tendsto (coefficient hβ) atTop (𝓝 (Dipole.corr (freeState β))) := by
  refine tendsto_pi_nhds.mpr fun p => (tendsto_readCharge hβ p).congr' ?_
  filter_upwards [(Dipole.local_charge p).finite hβ,
    eventually_ge_atTop ({0} : Finset Site)] with Λ h hΛ
  have h₀ := hΛ (Finset.mem_singleton_self 0)
  rw [coefficient,dite_eq_left h₀,h h₀]

private def value (P Q : XY.Charge Site) (p : I → XY.Charge Site) (a : I → ℝ)
    (t : ℝ) (c : XY.Charge Site → ℝ) :=
  Compute.entry c P Q 1 1 + 2*t*(∑ i, a i * Compute.entry c P Q (p i) (p i)) +
    t^2*(∑ i, ∑ j, a i*a j * Compute.entry c P Q (p i*p j) (p i/p j))

private theorem continuous_value (P Q : XY.Charge Site) (p : I → XY.Charge Site)
    (a : I → ℝ) (t : ℝ) : Continuous (value P Q p a t) := by
  have hc (r s : XY.Charge Site) :
      Continuous (fun c : XY.Charge Site → ℝ => Compute.entry c P Q r s) := by
    unfold Compute.entry Compute.triple Compute.pair
    fun_prop
  unfold value
  exact ((hc 1 1).add ((continuous_finsetSum _ (fun i _ => (hc (p i) (p i)).const_mul (a i))).const_mul
    (2*t))).add ((continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ =>
      (hc (p i*p j) (p i/p j)).const_mul (a i*a j)))).const_mul (t^2))

theorem polynomial_free (hβ : 0 ≤ β) (hν : IsFreeBoundaryState β ν) (P Q : XY.Charge Site)
    (p : I → XY.Charge Site) (a : I → ℝ) (t : ℝ) :
    0 ≤ entry ν P Q 1 1 + 2*t*(∑ i, a i * entry ν P Q (p i) (p i)) +
      t^2*(∑ i, ∑ j, a i*a j * entry ν P Q (p i*p j) (p i/p j)) := by
  rw [free_unique hν (freeState_free hβ)]
  refine ge_of_tendsto (((continuous_value P Q p a t).tendsto _).comp (convergence hβ)) ?_
  filter_upwards [eventually_ge_atTop ({0} : Finset Site)] with Λ hΛ
  have h₀ := hΛ (Finset.mem_singleton_self 0)
  let g := Bridge.freeGraph hβ Λ
  let d := relabel (retract h₀)
  have hh := Finite.polynomial g.charge g.coupling (d P) (d Q) (fun i => d (p i)) a g.nonneg t
  simpa only [Function.comp_apply,value,Compute.entry,Compute.triple,Compute.pair,
    coefficient,dite_eq_left h₀,map_mul,map_div,map_one,d,g] using hh

theorem polynomial (hν : Length.Return.Active ν) (P Q : XY.Charge Site)
    (p : I → XY.Charge Site) (a : I → ℝ) (t : ℝ) :
    0 ≤ entry ν P Q 1 1 + 2*t*(∑ i, a i * entry ν P Q (p i) (p i)) +
      t^2*(∑ i, ∑ j, a i*a j * entry ν P Q (p i*p j) (p i/p j)) := by
  obtain ⟨β,hβ,rfl⟩ := hν
  exact polynomial_free hβ.1.le (freeState_free hβ.1.le) P Q p a t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica
end
