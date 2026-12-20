module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Pair
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Delete

/-! Finite conditional inequalities before and after removing one
interior interaction, scalar-phase/README.md §7.1 and scalar-phase/finite.md.
The exterior signs are arbitrary in the second ensemble. -/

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

theorem update_le_plus (hb : 0 ≤ β) (hx : x ∈ box r) (hy : y ∈ box r)
    (σ : SpinConfiguration 1) :
    readings (updateLaw β (box r) σ) (pair x y) ≤ readings (plusLaw β r) (pair x y) := by
  rw [update_pair hx hy,plus_pair hx hy]
  refine (le_abs_self _).trans (abs_expectation_le_of_abs_coupling_le _ _ _ _ ?_ _)
  exact fun e _ => coupling_le r hb (fun z => (abs_coordinate (σ z)).le) e

def loss (β : ℝ) (a c : ℝ) : ℝ := Real.cosh β * a - Real.sinh β * c

theorem pair_term {e : LatticeBond} (x : Site) (r : ℕ) :
    monomial (atom r x + atom r e.1 + term r e) =
      monomial (atom r x + atom r (target e)) := by
  funext η
  simp only [term,monomial_add]
  have h : monomial (atom r e.1) η * monomial (atom r e.1) η = 1 := by
    rw [← sq,← sq_abs,monomial_abs,one_pow]
  rw [mul_assoc,← mul_assoc (monomial (atom r e.1) η),h,one_mul]

theorem add_term_eq (x : Site) (e : LatticeBond) (r : ℕ) (k : LatticeBond → ℝ) :
    expectation (bonds r) (term r) k (atom r x + atom r e.1 + term r e) =
      expectation (bonds r) (term r) k (atom r x + atom r (target e)) := by
  simp only [expectation,numerator,pair_term]

theorem update_delete (hb : 0 ≤ β) (hx : x ∈ box r) {e : LatticeBond} (he : internal r e)
    (σ : SpinConfiguration 1) :
    let P := plusLaw β r
    let M := updateLaw β (box r) σ
    loss β (readings M (pair x e.1)) (readings M (pair x (target e))) *
      loss β 1 (readings P (pair e.1 (target e))) ≤
    loss β (readings P (pair x e.1)) (readings P (pair x (target e))) *
      loss β 1 (readings M (pair e.1 (target e))) := by
  let k := coupling r β (fun x => (σ x).val 0)
  have h := delete_compare (term r) k (fun _ => β)
    (fun f _ => coupling_le r hb (fun z => (abs_coordinate (σ z)).le) f)
    (internal_mem he) (coupling_interior he β _) (atom r x + atom r e.1)
  rw [add_term_eq,add_term_eq] at h
  dsimp only
  rw [update_pair hx he.1,update_pair hx he.2,plus_pair he.1 he.2,
    plus_pair hx he.1,plus_pair hx he.2,update_pair he.1 he.2]
  simp only [loss,mul_one]
  exact h

theorem loss_pos (hb : 0 ≤ β) {z : ℝ} (hz : |z| ≤ 1) : 0 < loss β 1 z := by
  have h := mul_le_of_le_one_right (Real.sinh_nonneg_iff.mpr hb) ((le_abs_self z).trans hz)
  rw [loss,mul_one]
  exact (Real.exp_pos (-β)).trans_le (by
    rw [← Real.cosh_sub_sinh]
    exact sub_le_sub_left h _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
end
