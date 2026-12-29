module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Signal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The negative radial flow is paid by the actual short secants
at the same center. The endpoint singularity costs a quarter power
and is integrated before taking the final bound in the side count. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained

open Filter MeasureTheory Set Real StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.Loop
open Probe.Straight Window.Pulse
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {α t p A : ℝ}
variable {S : Finset Sweep.Site → ℝ} {M : ℝ}

open Probe.Straight.Edge
variable {n : ℕ} {L : ℝ}

private noncomputable def bill (A : ℝ) (n : ℕ) (L z : ℝ) :=
  8*(kernel n L z*A) + 8*(n:ℝ)^(1/4:ℝ)*A

private theorem bill_bound (hn : 2 ≤ n) (hl : 0 < L) (ha : 0 ≤ A) :
    IntegrableOn (bill A n L) (Ioo 0 L) ∧
    (∫ z in Ioo 0 L, bill A n L z) ≤ 32*A*((n:ℝ)^(1/4:ℝ)*(1+L)) := by
  obtain ⟨hi,h⟩ := kernel_integral hl hn
  have hc : IntegrableOn (fun _ => 8*(n:ℝ)^(1/4:ℝ)*A) (Ioo 0 L) :=
    integrableOn_const measure_Ioo_lt_top.ne
  refine ⟨((hi.mul_const A).const_mul 8).add hc,?_⟩
  unfold bill
  rw [integral_add ((hi.mul_const A).const_mul 8) hc,integral_const_mul,integral_mul_const,
    setIntegral_const,Real.volume_real_Ioo,sub_zero,max_eq_left hl.le,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right h ha,
    mul_nonneg (by positivity : 0 ≤ (n:ℝ)^(1/4:ℝ)) ha]

theorem descent (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α)
    (hp : p ∈ Ioc (0:ℝ) (1/384)) (hn : 2 ≤ n) (hl : 0 < L)
    (h : Budget (entropy ν) α p t A) :
    (∀ᵐ v : ℝ, IntegrableOn (fun z => lowerCost (entropy ν) n L z (t+v+z)) (Ioo 0 L)) ∧
    Estimate α t (fun x => ∫ z in Ioo 0 L, lowerCost (entropy ν) n L z (x+z))
      (exp (α*L) * (32*A*((n:ℝ)^(1/4:ℝ)*(1+L)))) := by
  have hs := Plane.strip hν
  have hf := Plane.reflection hν
  have hA := zero_le_one.trans h.one
  have hu : Estimate α t (moment (entropy ν)) A := by
    obtain ⟨hi,hm⟩ := Signal.moment hs hf ha (Prefix.straight hν ha t) hp
    exact ⟨hi,hm.trans h.signal⟩
  obtain ⟨hi,hb⟩ := bill_bound hn hl hA
  refine path ha (lowerCost_measurable hs hf hn L)
    (lowerCost_nonneg hs hf hn L) ?_ hi hb
  intro z hz
  have hv := shortSide_valid hn L z
  have hr : Estimate α t (arm (entropy ν) (shortSide n L z)) (kernel n L z * A) :=
    ⟨Prefix.secant hν ha hv.1 t,(h.arm _ hv).trans
      (mul_le_mul_of_nonneg_right (kernel_le hn hz.2) hA)⟩
  exact (hr.mul (by norm_num : (0:ℝ) ≤ 8)).add
    (hu.mul (by positivity : 0 ≤ 8*(n:ℝ)^(1/4:ℝ)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained
