module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Compare
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Plus

/-! Transfer the comparison and the single-bond deletion inequality
to a Gibbs law by averaging over its exterior before taking the volume
limit. This uses scalar-phase/README.md, sections 6–7. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open Filter
open scoped Topology

open MeasureTheory
open QFTModel.ONModel3D.StatisticalMechanics.Ising
open QFTModel.ONModel3D.Ising (spinEquiv spinEquiv_apply)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (BoxConfig boxExteriorSpin boxExteriorWeight boxExteriorExpectation
    boxExteriorWeight_eq_bonds boxExteriorPartition_pos boxExteriorExpectation_one
    boxExteriorExpectation_zero boxExteriorSpin_of_mem boxExteriorSpin_of_notMem
    boxExteriorWeight_pos boxBondTarget boxExpectation localSpin)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open scoped InnerProductSpace

variable {β : ℝ} {r : ℕ} {x y z : Site} {ν μ : ProbabilityMeasure (SpinConfiguration 1)}

theorem pair_le_plus (hb : 0 ≤ β) (hg : IsGibbsState β ν) (x y : Site) :
    readings ν (pair x y) ≤ readings (plus β) (pair x y) := by
  refine ge_of_tendsto (((continuous_readings_test (pair x y)).tendsto _).comp
    (tendsto_plus hb)) ?_
  filter_upwards [eventually_subset_box {x,y}] with r hr
  rw [gibbs_reading hg (box r)]
  refine (integral_mono (integrable_update_reading β (box r) (pair x y) ν)
    (integrable_const (readings (plusLaw β r) (pair x y)))
    (fun σ => update_le_plus hb (hr (by simp)) (hr (by simp)) σ)).trans_eq ?_
  rw [integral_const,probReal_univ,one_smul]
  rfl

private theorem average_delete (hb : 0 ≤ β) (hg : IsGibbsState β ν)
    (hx : x ∈ box r) {e : LatticeBond} (he : internal r e) :
    let P := plusLaw β r
    loss β (readings ν (pair x e.1)) (readings ν (pair x (target e))) *
      loss β 1 (readings P (pair e.1 (target e))) ≤
    loss β (readings P (pair x e.1)) (readings P (pair x (target e))) *
      loss β 1 (readings ν (pair e.1 (target e))) := by
  let A := pair x e.1
  let B := pair x (target e)
  let C := pair e.1 (target e)
  let a := Real.cosh β
  let b := Real.sinh β
  let P := plusLaw β r
  let L := loss β 1 (readings P C)
  let R := loss β (readings P A) (readings P B)
  have hi (F) := integrable_update_reading β (box r) F ν
  have h := integral_mono (((hi A).const_mul a |>.sub ((hi B).const_mul b)).mul_const L)
    (((integrable_const (a * 1)).sub ((hi C).const_mul b)).const_mul R)
    (fun σ => update_delete hb hx he σ)
  simp only [Pi.sub_apply] at h
  rw [integral_mul_const,integral_const_mul,integral_sub ((hi A).const_mul a) ((hi B).const_mul b),
    integral_sub (integrable_const _) ((hi C).const_mul b),integral_const_mul,integral_const_mul,
    integral_const_mul,integral_const_mul,integral_const,probReal_univ,one_smul,← gibbs_reading hg,← gibbs_reading hg,
    ← gibbs_reading hg] at h
  exact h

theorem pair_delete (hb : 0 ≤ β) (hg : IsGibbsState β ν) (x : Site) (e : LatticeBond) :
    let P := plus β
    loss β (readings ν (pair x e.1)) (readings ν (pair x (target e))) *
      loss β 1 (readings P (pair e.1 (target e))) ≤
    loss β (readings P (pair x e.1)) (readings P (pair x (target e))) *
      loss β 1 (readings ν (pair e.1 (target e))) := by
  have ht (u v : Site) : Tendsto (fun r => readings (plusLaw β r) (pair u v)) atTop
      (𝓝 (readings (plus β) (pair u v))) :=
    ((continuous_readings_test _).tendsto _).comp (tendsto_plus hb)
  dsimp only [loss]
  refine le_of_tendsto_of_tendsto
    (tendsto_const_nhds.mul (tendsto_const_nhds.sub ((ht e.1 (target e)).const_mul _)))
    ((((ht x e.1).const_mul _).sub ((ht x (target e)).const_mul _)).mul_const _) ?_
  filter_upwards [eventually_subset_box {x,e.1,target e}] with r hr
  exact average_delete hb hg (hr (by simp)) (e := e) ⟨hr (by simp),hr (by simp)⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
end
