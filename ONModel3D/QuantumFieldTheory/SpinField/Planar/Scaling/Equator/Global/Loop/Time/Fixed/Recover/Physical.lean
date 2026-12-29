module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Recover.Choose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Budget.Integral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Transfer the local price of the lattice junction to the fixed-angle
readout on the same radius law and with the same time cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Recover

open MeasureTheory Real Set StatisticalMechanics
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p x : ℝ}

theorem physical_of_price (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p) (hx : exp x ≤ 1/16)
    (hprice : ∀ (ρ : ProbabilityMeasure ℝ) (n : ℕ) (a : ℝ),
      (∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1:ℝ) 2) → a ∈ Ioc 0 (π/2) →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ s,
        |Probe.test ρ 1 n s (fun R r => Probe.impulse (entropy ν) R r -
          Probe.central (entropy ν) R r a)| ≤
          K*(1+∫ u in (0:ℝ)..1, budget (entropy ν) p x (s+u))) :
    ∃ (T : ℝ) (n : ℕ) (a K : ℝ) (ρ : ProbabilityMeasure ℝ),
      0 < T ∧ 0 < Ratio.mass T n ∧ a ∈ Ioc 0 (exp x/64) ∧ 0 ≤ K ∧
      (∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1:ℝ) 2) ∧
      ∀ s, |Probe.test ρ T n s (read (entropy ν) x a)| ≤
        K*(1+∫ u in 0..T, budget (entropy ν) p x (s+u)) := by
  obtain ⟨n,a,D,ρ,hn,ha,hD,hρ,hc⟩ := exists_comparison hν hx
  have ha' : a ∈ Ioc 0 (π/2) := ⟨ha.1,by linarith only [ha.2,hx,pi_gt_three]⟩
  obtain ⟨K,hK,hJ⟩ := hprice ρ n a hρ ha'
  refine ⟨1,n,a,D+(1/32:ℝ)*K,ρ,zero_lt_one,hn,ha,by positivity,hρ,fun s => ?_⟩
  let U := Probe.test ρ 1 n s (read (entropy ν) x a)
  let V := Probe.test ρ 1 n s (fun R r => Probe.impulse (entropy ν) R r -
    Probe.central (entropy ν) R r a)
  let B := ∫ u in (0:ℝ)..1, budget (entropy ν) p x (s+u)
  have hB : 0 ≤ B := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ =>
    zero_le_one.trans (budget_one hν hp hx _)
  have ht : |U| ≤ |U-(1/32:ℝ)*V|+(1/32:ℝ)*|V| := by
    have h := abs_sub_le U ((1/32:ℝ)*V) 0
    simpa only [sub_zero,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/32)] using h
  change |U| ≤ (D+(1/32:ℝ)*K)*(1+B)
  refine (ht.trans (add_le_add (hc s) (mul_le_mul_of_nonneg_left (hJ s)
    (by norm_num : (0:ℝ) ≤ 1/32)))).trans ?_
  nlinarith only [mul_nonneg hD hB]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Recover
end
