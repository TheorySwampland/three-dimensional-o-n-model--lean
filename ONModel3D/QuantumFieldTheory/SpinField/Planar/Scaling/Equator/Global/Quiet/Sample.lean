module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Separation

/-! Split the measured integer circle before passing to physical
limits. All the time and radius weights stay on the common test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet

open Filter Set Real MeasureTheory
open scoped Topology
open UniqueCFT.Geometry UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.ArcLoop
open Loop
open Potential (cutoff)

variable {S : Finset Sweep.Site → ℝ} {ρ : ProbabilityMeasure ℝ}
  {M T s : ℝ} {k n m : ℕ}

private theorem pole_cost (S : Finset Sweep.Site → ℝ)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1/2 : ℝ) 2) :
    Integrable (fun z => cutoff T n z.1 * Ratio.pole S (Probe.inner s z) (Probe.scale s z))
      (Probe.product ρ T) := by
  have hR := Probe.observed_inner hρ T s
  have hr := Probe.observed_scale ρ T s
  exact Probe.weighted (((Probe.disk S hR).add
    (Probe.disk S (hR.add ((Observed.const _ 2).mul hr)))).sub
      ((Observed.const _ 2).mul ((Probe.arc S (hR.add hr) hr _).sub
        (Probe.arc S (hR.add hr) hr _)))) n

private theorem twin_cost (S : Finset Sweep.Site → ℝ)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1/2 : ℝ) 2) (hm : 0 < m)
    (hk : k + 2 ≤ 12*m) :
    Integrable (fun z => cutoff T n z.1 *
      twin S (Probe.inner s z + Probe.scale s z) (Probe.scale s z) m k)
      (Probe.product ρ T) := by
  have hR := Probe.observed_inner hρ T s
  have hr := Probe.observed_scale ρ T s
  let f (j : ℕ) := Probe.arc S (hR.add hr) hr (j * Loop.arc m)
  have h := (((Observed.const _ 2).mul (f (k+1))).sub (f k)).sub (f (k+2))
  refine (Probe.weighted h n).congr ?_
  filter_upwards [Probe.gap hρ T s] with z hz
  exact congrArg (cutoff T n z.1 * ·) (twin_eq S hz hm hk).symm

theorem test_reading (hb : SiteBound S M)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1/2 : ℝ) 2) (hm : 0 < m)
    (T : ℝ) (n : ℕ) (s : ℝ) :
    Probe.test ρ T n s (fun R r => Lattice.value S R r m) =
      reading (Probe.test ρ T n s (Ratio.pole S))
        (fun k => Probe.test ρ T n s (fun R r => twin S (R+r) r m k)) m := by
  refine Eq.trans ?_ (integral_reading (n := m)
    (K := fun k z => cutoff T n z.1 *
      twin S (Probe.inner s z + Probe.scale s z) (Probe.scale s z) m k)
    (pole_cost (T := T) (n := n) (s := s) S hρ)
    (fun k _ hk => twin_cost S hρ hm hk))
  refine integral_congr_ae ?_
  filter_upwards [Probe.gap hρ T s] with z hz
  exact (congrArg (cutoff T n z.1 * ·) (value hb hz hm)).trans (reading_mul ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet
end
