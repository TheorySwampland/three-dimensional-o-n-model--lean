module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.NewtonPolarization
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Positivity

/-! The positive Newton integral of the unit cube in longitudinal-zero/proof.md,
lines 33 and 108–112. The same integrable density controls every cutoff
supported in the open cube with values in the unit interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open MeasureTheory Filter QFTInfra.Foundation
open Critical (RealTest)
open scoped Topology

def unitInterior : Set (Point 2) := {x | ∀ d, x d ∈ Set.Ioo (0 : ℝ) 1}

theorem isOpen_unitInterior : IsOpen unitInterior := by
  have he : unitInterior = ⋂ d, (fun x : Point 2 => x d) ⁻¹' Set.Ioo 0 1 := by
    ext x
    simp [unitInterior]
  rw [he]
  exact isOpen_iInter_of_finite fun d => isOpen_Ioo.preimage (continuous_apply d)

def unitNewton : ℝ :=
  ∫ p : Point 2 × Point 2,
    unitInterior.indicator (fun _ => (1 : ℝ)) p.1 *
      unitInterior.indicator (fun _ => (1 : ℝ)) p.2 /
        (4 * Real.pi * Real.sqrt (∑ i, (p.1 i - p.2 i)^2))

private def unitMark : Point 2 → ℝ := unitInterior.indicator (fun _ => (1 : ℝ))

private theorem unitMark_nonneg (x : Point 2) : 0 ≤ unitMark x :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) x

private def density (g : Point 2 → ℝ) (p : Point 2 × Point 2) : ℝ :=
  g p.1 * g p.2 / (4 * Real.pi * Real.sqrt (∑ i, (p.1 i - p.2 i)^2))

private theorem density_nonneg {g : Point 2 → ℝ} (hg : ∀ x, 0 ≤ g x) (p : Point 2 × Point 2) :
    0 ≤ density g p :=
  div_nonneg (mul_nonneg (hg p.1) (hg p.2)) (by positivity)

private theorem norm_density_le {g u : Point 2 → ℝ} (hg : ∀ x, 0 ≤ g x)
    (hu : ∀ x, g x ≤ u x) (p : Point 2 × Point 2) :
    ‖density g p‖ ≤ density u p := by
  rw [Real.norm_of_nonneg (density_nonneg hg p)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul (hu p.1) (hu p.2) (hg p.2) ((hg p.1).trans (hu p.1))) (by positivity)

private theorem integrable_unitDensity : Integrable (density unitMark) := by
  let χ : ContDiffBump (0 : Point 2) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let u : RealTest := χ.hasCompactSupport.toSchwartzMap χ.contDiff
  have hu (x : Point 2) : unitMark x ≤ u x := by
    by_cases hx : x ∈ unitInterior
    · have he : u x = 1 := by
        apply χ.one_of_mem_closedBall
        rw [Metric.mem_closedBall, dist_zero_right]
        refine (pi_norm_le_iff_of_nonneg χ.rIn_pos.le).mpr fun i => ?_
        rw [Real.norm_of_nonneg (hx i).1.le]
        exact (hx i).2.le
      rw [he, unitMark, Set.indicator_of_mem hx]
    · rw [unitMark, Set.indicator_of_notMem hx]
      exact χ.nonneg
  refine (integrable_newton_pair u u).mono' ?_
    (ae_of_all _ (norm_density_le unitMark_nonneg hu))
  have hm : Measurable unitMark := measurable_const.indicator isOpen_unitInterior.measurableSet
  exact (((hm.comp measurable_fst).mul (hm.comp measurable_snd)).div
    (by fun_prop)).aestronglyMeasurable

theorem unitNewton_pos : 0 < unitNewton := by
  let U := {p : Point 2 × Point 2 |
    p.1 ∈ unitInterior ∧ p.2 ∈ unitInterior ∧ p.1 0 < p.2 0}
  have ho : IsOpen U :=
    (isOpen_unitInterior.preimage continuous_fst).inter
      ((isOpen_unitInterior.preimage continuous_snd).inter (isOpen_lt
        ((continuous_apply 0).comp continuous_fst) ((continuous_apply 0).comp continuous_snd)))
  have hn : U.Nonempty := by
    refine ⟨(fun _ => 1 / 4, fun _ => 3 / 4), ?_⟩
    norm_num [U, unitInterior]
  refine (integral_pos_iff_support_of_nonneg (density_nonneg unitMark_nonneg)
    integrable_unitDensity).mpr ((ho.measure_pos volume hn).trans_le (measure_mono ?_))
  intro p hp
  have hs : 0 < ∑ i, (p.1 i - p.2 i)^2 :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨0, Finset.mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.mpr hp.2.2.ne)⟩
  change density unitMark p ≠ 0
  rw [density, unitMark, Set.indicator_of_mem hp.1, Set.indicator_of_mem hp.2.1]
  positivity

theorem tendsto_unitNewton {f : ℕ → RealTest}
    (hf : ∀ l x, f l x ∈ Set.Icc (0 : ℝ) 1)
    (hz : ∀ l x, f l x ≠ 0 → x ∈ unitInterior)
    (he : ∀ x ∈ unitInterior, ∀ᶠ l in atTop, f l x = 1) :
    Tendsto (fun l => newtonPair (f l) (f l)) atTop (𝓝 unitNewton) := by
  have hout (l : ℕ) (x : Point 2) (hx : x ∉ unitInterior) : f l x = 0 :=
    by_contra fun hn => hx (hz l x hn)
  have hm (l : ℕ) (x : Point 2) : f l x ≤ unitMark x := by
    by_cases hx : x ∈ unitInterior
    · rw [unitMark, Set.indicator_of_mem hx]
      exact (hf l x).2
    · rw [unitMark, Set.indicator_of_notMem hx, hout l x hx]
  have hlim (x : Point 2) : ∀ᶠ l in atTop, f l x = unitMark x := by
    by_cases hx : x ∈ unitInterior
    · rw [unitMark, Set.indicator_of_mem hx]
      exact he x hx
    · rw [unitMark, Set.indicator_of_notMem hx]
      exact Eventually.of_forall fun l => hout l x hx
  refine tendsto_integral_of_dominated_convergence
    (F := fun l => density (f l)) (f := density unitMark) (density unitMark)
    (fun l => (integrable_newton_pair (f l) (f l)).aestronglyMeasurable)
    integrable_unitDensity (fun l => ae_of_all _
      (norm_density_le (fun x => (hf l x).1) (hm l))) ?_
  refine ae_of_all _ fun p => tendsto_const_nhds.congr' ?_
  filter_upwards [hlim p.1, hlim p.2] with l hl hr
  simp only [density, hl, hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
