module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Growth
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-! Domination is simultaneous in the motion parameter. In particular
the exceptional set of centers in the Ward coefficient bound is
chosen before varying the point. This justifies the next Ward step. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic

open Filter MeasureTheory
open Delete.Exterior.Packing (History Admits Active sites)
open Delete.Exterior.Packing renaming Geometry → PackingGeometry
open scoped Classical Topology

variable {E J : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [Fintype J]
    [BorelSpace E] [SecondCountableTopology E]
    {ν : Measure E} {c B A δ R q r t : ℝ} {M p n : ℕ}
    {K : Coefficients E J} {F : Readout E J} {s : Slots E J} {d : Fin 3} {k : ℕ}

omit [SecondCountableTopology E] in
theorem Growth.common (h : Growth c A R q r n F) (hc : 0 < c)
    (hA : 0 ≤ A) (hR : 0 ≤ R) (hq : 0 ≤ q)
    (hs : History c s) (ha : Active ν c δ s (K s d))
    (hp : (sites s).card ≤ p) (hk : k ≤ 2*p) :
    ∀ᵐ y ∂ν, ∀ t ∈ Metric.ball (0:ℝ) r, ‖insertion K F s k d t y‖ ≤
      cap c (sites s) (δ * A^((sites s).card+1) * bound R q n (p+1)) y := by
  filter_upwards [ha] with y hy t ht
  have hy' : Active (Measure.dirac y) c δ s (K s d) := by
    rw [Active,ae_dirac_eq]
    exact hy
  have he := insertion_le hy' hc hA (bound_nonneg hR hq n (p+1))
    (h.child hc hs hp hk ht)
  rw [ae_dirac_eq] at he
  exact he

theorem Layer.integral_deriv (hl : Layer ν c r K F)
    (hg : PackingGeometry ν c B M) (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (ha : ∀ s, History c s → ∀ d, Active ν c δ s (K s d))
    (h : Growth c A R (ratio c B A δ M) r n F) (hs : History c s)
    (k : ℕ) (d : Fin 3) (ht : t ∈ Metric.ball (0:ℝ) r) :
    HasDerivAt (fun u => ∫ y, insertion K F s k d u y ∂ν)
      (∫ y, insertion K (next F) s k d t y ∂ν) t := by
  let p := (sites s).card + k
  have hp : (sites s).card ≤ p := by unfold p; omega
  have hk : k ≤ 2*p := by unfold p; omega
  have hq := (ratio_pos hg hA hδ).le
  have hm := Metric.isOpen_ball.mem_nhds ht
  have hi := (h.estimate hg hA hδ hR hq ha hl hs hp hk ht d).1
  have hv := (h.step hg hA hδ hR ha hl).common hg.positive hA hR hq hs (ha s hs d) hp hk
  have hb := bound_nonneg hR hq (n+1) (p+1)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := insertion K F s k d) (F' := insertion K (next F) s k d) hm
    (eventually_of_mem hm (hl.measured s hs k d)) hi (hl.insertion_measured hs (ha s hs d) k ht)
    hv (cap_integrable hg hs (by positivity)) (hl.insertion_deriv hs (ha s hs d) k)).2

theorem Layer.derivative (hl : Layer ν c r K F)
    (hg : PackingGeometry ν c B M) (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (ha : ∀ s, History c s → ∀ d, Active ν c δ s (K s d))
    (h : Growth c A R (ratio c B A δ M) r n F) :
    Layer ν c r K (next F) := by
  refine ⟨fun s hs k d _ ht => hl.insertion_measured hs (ha s hs d) k ht,?_⟩
  intro s hs k t ht
  have hd : HasDerivAt (speed ν K F s k) (speed ν K (next F) s k t) t := by
    unfold speed
    exact (((hl.step s hs (k-1) t ht).differentiableAt.hasDerivAt).const_mul _).add
      (HasDerivAt.fun_sum fun d _ => hl.integral_deriv hg hA hδ hR ha h hs k d ht)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds ht] with u hu
  exact (hl.step s hs k u hu).deriv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic
