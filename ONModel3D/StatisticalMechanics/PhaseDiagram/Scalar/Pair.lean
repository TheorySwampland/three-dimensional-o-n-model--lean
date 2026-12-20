module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Box

/-! Boolean spin readings on an arbitrary interior pair, and their
one-bond products in scalar-phase/README.md, sections 1.1 and 7.1. -/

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

def pair (x y : Site) : C(SpinConfiguration 1,ℝ) := siteProbe x * siteProbe y

theorem pair_apply (x y : Site) (σ : SpinConfiguration 1) :
    pair x y σ = (σ x).val 0 * (σ y).val 0 := rfl

theorem pair_eq (x y : Site) (σ : SpinConfiguration 1) :
    pair x y σ = ⟪(σ x).val,(σ y).val⟫_ℝ := (inner_one _ _).symm

theorem pair_bond (e : LatticeBond) : pair e.1 (target e) = bondValue 1 e :=
  ContinuousMap.ext (pair_eq _ _)

theorem pair_comm (x y : Site) : pair x y = pair y x := mul_comm _ _

theorem pair_self (x : Site) : pair x x = 1 := by
  ext σ
  rw [pair_apply,← sq,← sq_abs,abs_coordinate,one_pow]
  rfl

theorem pair_mul (x y z : Site) : pair x y * pair y z = pair x z := by
  ext σ
  simp only [ContinuousMap.mul_apply,pair_apply,← mul_assoc]
  rw [mul_assoc _ _ ((σ y).val 0),← sq,← sq_abs,abs_coordinate,one_pow,mul_one]

theorem pair_read (ht : IsTranslationInvariant ν) (x y : Site) :
    readings ν (pair x y) = spinTwoPoint ν (y-x) := by
  rw [readings]
  simp only [pair_eq]
  exact integral_spin_inner_eq ht _ _

theorem abs_readings_pair (ν : ProbabilityMeasure (SpinConfiguration 1)) (x y : Site) :
    |readings ν (pair x y)| ≤ 1 := by
  refine (abs_integral_le_integral_abs).trans ?_
  simp [pair_apply, abs_mul, abs_coordinate]

theorem fill_atom (hx : x ∈ box r) (σ : SpinConfiguration 1) (η : BoxConfig r) :
    (fillRegion (box r) σ (patternEquiv (box r) η) x).val 0 =
      monomial (atom r x) η := by
  rw [fillRegion,dite_eq_left hx,mono_atom hx]
  exact spinEquiv_apply _

theorem fill_pair (hx : x ∈ box r) (hy : y ∈ box r) (σ : SpinConfiguration 1)
    (η : BoxConfig r) :
    pair x y (fillRegion (box r) σ (patternEquiv (box r) η)) = monomial (atom r x+atom r y) η := by
  rw [pair_apply,fill_atom hx,fill_atom hy,monomial_add]

theorem volume_pair (hx : x ∈ box r) (hy : y ∈ box r) (β : ℝ) (b : Site → SpinSpace 1)
    (σ : SpinConfiguration 1) :
    readings (volumeLaw β (box r) b σ) (pair x y) =
      expectation (bonds r) (term r) (coupling r β (fun x => b x 0)) (atom r x+atom r y) := by
  rw [readings,integral_volumeLaw,finiteExpectation_box,← expectation_eq]
  simp only [fill_pair hx hy]

theorem update_pair (hx : x ∈ box r) (hy : y ∈ box r) (β : ℝ) (σ : SpinConfiguration 1) :
    readings (updateLaw β (box r) σ) (pair x y) =
      expectation (bonds r) (term r) (coupling r β (fun x => (σ x).val 0)) (atom r x+atom r y) :=
  volume_pair hx hy β (fun x => (σ x).val) σ

theorem plus_pair (hx : x ∈ box r) (hy : y ∈ box r) (β : ℝ) :
    readings (plusLaw β r) (pair x y) =
      expectation (bonds r) (term r) (fun _ => β) (atom r x+atom r y) := by
  rw [plusLaw,volume_pair hx hy]
  have h : (fun _ : Site => (spinEquiv true).val 0) = (fun _ => 1) := by
    simp only [spinEquiv_apply,ite_true]
  rw [h,show coupling r β (fun _ => 1) = (fun _ => β) from funext (coupling_plus r β)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
end
