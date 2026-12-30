module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Extension.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Table
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Extension.Layer
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Extension.Table
import Mathlib.Tactic.Positivity

/-! Assemble the scalar series in the closed subspace of bounded
measurable tables. Every homogeneous layer is a finite sum of
measurable coefficients times fixed multilinear maps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic

open Filter Selection.Projection MvPowerSeries
open UniqueCFT.Rigidity.Approx
open UniqueCFT.Rigidity.Arc (scalar)
open scoped Topology ENNReal

variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {q : Ω → Formal ι} {K r : ℝ}

private theorem measurable_layer (hm : ∀ d, Measurable fun t => coeff d (q t))
    {n : ℕ} (x : Fin n → ι → ℝ) :
    Measurable fun t => layers (q t) n x := by
  let e : ContinuousMultilinearMap ℝ (fun _ : Fin n => ι → ℝ) ℂ →+ ℂ :=
    ContinuousMultilinearMap.applyAddHom x
  change Measurable fun t => e (layers (q t) n)
  simp only [layers,map_sum]
  refine Finset.measurable_sum _ fun d hd => ?_
  simp only [dite_eq_left (mem_level.mp hd)]
  exact (hm d).mul (measurable_const (a := unitTerm d (mem_level.mp hd) x))

private theorem borel_layer (hm : ∀ d, Measurable fun t => coeff d (q t))
    {n : ℕ} (hk : 0 ≤ K) (hb : ∀ t, ‖layers (q t) n‖ ≤ K) :
    ∃ f : ContinuousMultilinearMap ℝ (fun _ : Fin n => ι → ℝ) (Network.Table.Map Ω),
      ‖f‖ ≤ K ∧ ∀ x t, f x t = (layers (q t) n x).re := by
  obtain ⟨g,hg,he⟩ := Extension.layer
    (fun t : Network.Table.Label Ω => layers (q t.val) n) hk (fun t => hb t.val)
  have h (x) : g x ∈ Network.Table.borel Ω := by
    change Measurable (fun t : Ω => g x (Network.Table.Label.of t))
    simp_rw [he]
    exact Complex.continuous_re.measurable.comp (measurable_layer hm x)
  refine ⟨g.codRestrict (Network.Table.borel Ω) h,?_,fun x t => he x (Network.Table.Label.of t)⟩
  exact ContinuousMultilinearMap.opNorm_le_bound hk (fun x => g.le_of_opNorm_le hg x)

/-- Realize the coordinatewise real parts at a single radius in the
supremum norm, retaining measurability at every input. -/
theorem assemble [DecidableEq ι] (hm : ∀ d, Measurable fun t => coeff d (q t))
    (hr : 0 < r) (hK : 0 ≤ K) (hq : ∀ t, Bound (q t) Finsupp.degree r K) :
    ∃ Z : (ι → ℝ) → Network.Table.Map Ω, AnalyticAt ℝ Z 0 ∧
      ∀ t, scalar (fun x => Z x t) = realSeries (q t) := by
  have hb (n) (t) : ‖layers (q t) n‖ ≤ K / r^n :=
    (le_div_iff₀ (pow_pos hr _)).mpr ((hq t).layers_bound hr.le n)
  choose p hp he using fun n => borel_layer hm (by positivity) (hb n)
  let u : FormalMultilinearSeries ℝ (ι → ℝ) (Network.Table.Map Ω) := p
  let s : NNReal := ⟨r,hr.le⟩
  have hs : 0 < s := hr
  have hh (n) : ‖p n‖ * r^n ≤ K := (le_div_iff₀ (pow_pos hr n)).mp (hp n)
  have hu : 0 < u.radius := (ENNReal.coe_pos.mpr hs).trans_le (u.le_radius_of_bound K hh)
  have ha := u.hasFPowerSeriesOnBall hu
  refine ⟨u.sum,ha.analyticAt,fun t => ?_⟩
  have hc : Conv (q t) := ⟨r,hr,K,hq t⟩
  have h₁ := (Network.Table.eval t).comp_hasFPowerSeriesOnBall ha
  refine Extension.scalar_of_eval (g := fun x => u.sum x t) h₁.analyticAt hc ?_
  obtain ⟨_,ht⟩ := hc.expansion
  have h₂ := Complex.reCLM.comp_hasFPowerSeriesOnBall ht
  have heq : (Network.Table.eval t).compFormalMultilinearSeries u =
      Complex.reCLM.compFormalMultilinearSeries (layers (q t)) := by
    funext n
    ext x
    exact he n x t
  rw [heq] at h₁
  filter_upwards [h₁.eventually_hasSum_sub,h₂.eventually_hasSum_sub] with x hx hy
  exact hx.unique hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic
end
