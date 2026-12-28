module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Realization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Probe

/-! Vanishing of the lattice difference detects scale invariance on
a single realizing sequence as well as on the full cluster set. The
global stationarity theorem therefore gives the qualitative limit of
the residual without any quantitative estimate on the speed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open Speed (spacing)
open Equator.Orbit (timeAct)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)

include hν hS hp

theorem tendsto_iff {α : Type*} {F : Filter α} {u : α → ℝ}
    (hu : Tendsto u F atTop) (i : Separate.Test) :
    Tendsto (fun x => deriv (fun t => Separate.read i (law ν S (probeUnit ν S p) (spacing t)))
      (u x)) F (𝓝 0) ↔
    Tendsto (fun x => residual ν (spacing (u x)) p i) F (𝓝 0) := by
  obtain ⟨L, U, C, hL, -, -, hc⟩ := comparison hν hS hp i
  have ha : Tendsto (fun x => C * (spacing (u x)).val ^ 2) F (𝓝 0) := by
    simpa only [sq, mul_zero, spacing, Function.comp_apply] using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp hu).mul
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hu)).const_mul C
  rw [tendsto_zero_iff_abs_tendsto_zero, tendsto_zero_iff_abs_tendsto_zero
    (fun x => residual ν (spacing (u x)) p i)]
  constructor
  · intro h
    have hr := (h.const_mul U).add ha
    rw [mul_zero, zero_add] at hr
    exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
      ((hu.eventually hc).mono fun _ ht => ht.2) hr
  · intro h
    have hd := (h.add ha).div_const L
    rw [zero_add, zero_div] at hd
    exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
      ((hu.eventually hc).mono fun _ ht => (le_div_iff₀' hL).mpr ht.1) hd

theorem scales_iff_on {a : ℕ → Spacing} {μ : FieldLaw 2} (ha : Vanishing a)
    (hY : Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 μ)) :
    (∃ Δ, Scales μ Δ) ↔ ∀ i, Tendsto (fun j => residual ν (a j) p i) atTop (𝓝 0) := by
  have ht := Speed.tendsto_neg_log ha
  rw [scales_iff_deriv_on hν hS hp ht (by simpa only [Speed.spacing_neg_log] using hY)]
  exact forall_congr' fun i => by
    simpa only [Speed.spacing_neg_log] using tendsto_iff hν hS hp ht i

theorem scales_iff :
    (∀ μ ∈ clusterLaws ν S p, ∃ Δ, Scales μ Δ) ↔
      ∀ i, Tendsto (fun t => residual ν (spacing t) p i) atTop (𝓝 0) := by
  rw [scales_iff_deriv_tendsto_zero hν hS hp]
  exact forall_congr' (tendsto_iff hν hS hp tendsto_id)

theorem tendsto_of_global {m : FieldLaw 2 → ℝ} {b : ℝ → ℝ} {t₀ : ℝ}
    (h : Equator.Global (clusterLaws ν S p) (timeAct p) m b t₀) (i : Separate.Test) :
    Tendsto (fun t => residual ν (spacing t) p i) atTop (𝓝 0) :=
  (scales_iff hν hS hp).mp (fun _ hμ => ⟨_, h.scales hν hS hp hμ⟩) i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate
