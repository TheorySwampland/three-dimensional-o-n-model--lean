module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Local.Gain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Local.Rate

/-! The contribution of either Taylor error tends to zero.
The input moments are taken on cubes comparable to the support. All
subsequent radii and the summation over roots are handled here. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Local

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open ContactGrid QFTInfra.CFT
open Critical.Interaction hiding radius
open NonGaussian
open Mesh Displacement


variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {X : Observable} {K : Set (Point 2)} {u : Test}

variable {h : ℕ → ℝ} {R : Region u} {a δ A d ε : ℝ} {k : ℕ}
    {Y : ℕ → Site → Observable} {P : ℕ → Observable → ℝ → Prop}

/-- Local moment and symmetry data before the transfer to a distant wall. -/
def Initial (R : Region u) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (h : ℕ → ℝ) (A : ℝ) (k : ℕ) (P : ℕ → Observable → ℝ → Prop)
    (Y : ℕ → Site → Observable) : Prop :=
  ∃ C K q : ℝ, 0 < C ∧ 0 < K ∧ ∀ᶠ n in atTop, ∀ x ∈ R.roots (mesh n),
    let r := reportRadius h C A n
    let B := cost k A K q (h n)
    Reading ν r (Y n x) B ∧ P r (Y n x) B

theorem Initial.tendsto_total (hi : Initial R ν h A k P Y) (hg : WallGain ν d P)
    (hd : 0 < d) (he : d + k = 3 + ε) (hε : 0 < ε)
    (hν : IsFreeBoundaryState betaChi ν) (hw : WallComparison ν) (hp : SpinPrediction z)
    (hh : ReportScaleBound h a δ) (ht : Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop)
    (hA : 0 ≤ A) :
    Tendsto (fun n => R.total ν z n (h n) (Y n)) atTop (𝓝 0) := by
  obtain ⟨C, K, q, hC, hK, hi⟩ := hi
  obtain ⟨ρ, hρ, U, hU, hu⟩ := R.comparison hν hw hp hh.tendsto_zero
  obtain ⟨m, hm, V, hV, hv⟩ := hg
  have ht' := (tendsto_gain_cost hh he hε A V K q
    (show 0 < 4 * C / ρ by positivity)).const_mul U
  rw [mul_zero] at ht'
  refine squeeze_zero_norm' ?_ ht'

  filter_upwards [hi, hu, (hh.tendsto_radius hC hA ht).eventually hv,
    hh.radius_fits hC hA ht m hρ, radius_ratio hh ht hC hA hρ, hh.positive,
    hh.tendsto_log.eventually_ge_atTop 0] with n hn hu' hv' hm' hr hn' hx
  change 0 ≤ Real.log (1 / h n) at hx
  have hD : 0 < depth A (h n) := Real.rpow_pos_of_pos (by positivity) _
  have hW : 0 < width A (h n) := mul_pos hn' hD
  have hB : 0 ≤ cost k A K q (h n) := by unfold cost; positivity
  rw [Real.norm_eq_abs]
  refine hu' (Y n) _ (by positivity) (fun x hmem => ?_)
  obtain ⟨hX, hP⟩ := hn x hmem
  have hle := (Nat.le_mul_of_pos_left (reportRadius h C A n) hm).trans hm'
  refine ⟨hX.box.measurable, hX.box.memLp.integrable (by norm_num),
    dependsOn_box_mono hle hX.box.dependsOn, ?_⟩
  refine (hv' _ _ hB hX hP _ hm').trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hr hd.le) hV.le) hB

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Local
end
