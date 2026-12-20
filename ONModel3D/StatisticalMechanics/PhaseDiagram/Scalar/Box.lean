module

public import ONModel3D.StatisticalMechanics.Ising.Box
public import ONModel3D.StatisticalMechanics.PhaseDiagram.BondReading
public import NonzeroQFT.TorusBoundaryComparisonSpin
import Mathlib.Tactic.Ring

/-! A single set of touching bonds for the two Boolean box laws and
for deleting any one of their common interior bonds. See scalar-phase/README.md,
sections 1 and 7, and scalar-phase/finite.md, lines 5–11. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open Filter
open scoped Topology

open Filter MeasureTheory
open QFTModel.ONModel3D.StatisticalMechanics.Ising
open QFTModel.ONModel3D.Ising (spinEquiv spinEquiv_apply)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (BoxConfig boxExteriorSpin boxExteriorWeight boxExteriorExpectation
    boxExteriorWeight_eq_bonds boxExteriorPartition_pos boxExteriorExpectation_one
    boxExteriorExpectation_zero boxExteriorSpin_of_mem boxExteriorSpin_of_notMem
    boxExteriorWeight_pos boxBondTarget boxExpectation localSpin)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open scoped Topology InnerProductSpace

variable {β : ℝ} {r : ℕ} {x y z : Site} {ν μ : ProbabilityMeasure (SpinConfiguration 1)}

abbrev BoxSite (r : ℕ) := ↥(ConstructiveQFT.Model.Ising3D.ScalingLimit.box r)

abbrev Index (r : ℕ) := BoxSite r → ℕ

def atom (r : ℕ) (x : Site) : Index r :=
  if h : x ∈ box r then Pi.single (⟨x,h⟩ : BoxSite r) 1 else 0

def term (r : ℕ) (e : LatticeBond) : Index r := atom r e.1 + atom r (target e)

def exterior (r : ℕ) (b : Site → ℝ) (x : Site) : ℝ := if x ∈ box r then 1 else b x

def coupling (r : ℕ) (β : ℝ) (b : Site → ℝ) (e : LatticeBond) : ℝ :=
  β * (exterior r b e.1 * exterior r b (target e))

def bonds (r : ℕ) : Finset LatticeBond := incidentBonds (box r)

def internal (r : ℕ) (e : LatticeBond) : Prop := e.1 ∈ box r ∧ target e ∈ box r

instance internalDecidable (r : ℕ) (e : LatticeBond) : Decidable (internal r e) := by
  unfold internal
  infer_instance

theorem internal_mem {e : LatticeBond} (he : internal r e) : e ∈ bonds r :=
  mem_incident.mpr (.inl he.1)

theorem mono_atom (hx : x ∈ box r) (η : BoxConfig r) :
    monomial (atom r x) η = sign (η ⟨x,hx⟩) := by
  rw [atom, dite_eq_left hx, monomial, Finset.prod_eq_single (⟨x,hx⟩ : BoxSite r)]
  · simp
  · intro y _ hy
    simp [Pi.single_eq_of_ne hy]
  · simp

theorem exterior_spin (r : ℕ) (b : Site → ℝ) (η : BoxConfig r) (x : Site) :
    boxExteriorSpin r b η x = exterior r b x * monomial (atom r x) η := by
  by_cases hx : x ∈ box r
  · rw [boxExteriorSpin_of_mem hx,mono_atom hx,exterior,ite_eq_left hx,one_mul]
    rfl
  · rw [boxExteriorSpin_of_notMem hx,exterior,ite_eq_right hx,atom,dite_eq_right hx,
      monomial_zero,mul_one]

theorem atom_plus (r : ℕ) (η : BoxConfig r) (x : Site) :
    monomial (atom r x) η = localSpin .plus η x := by
  have h : exterior r (fun _ => 1) x = 1 := by simp [exterior]
  simpa only [ConstructiveQFT.Model.Ising3D.ScalingLimit.boxExteriorSpin_one,h,one_mul] using
    (exterior_spin r (fun _ => 1) η x).symm

theorem coupling_plus (r : ℕ) (β : ℝ) (e : LatticeBond) :
    coupling r β (fun _ => 1) e = β := by simp [coupling,exterior]

theorem coupling_interior {e : LatticeBond} (he : internal r e) (β : ℝ) (b : Site → ℝ) :
    coupling r β b e = β := by simp [coupling,exterior,he.1,he.2]

theorem coupling_free (r : ℕ) (β : ℝ) (e : LatticeBond) :
    coupling r β (fun _ => 0) e = if internal r e then β else 0 := by
  by_cases hx : e.1 ∈ box r <;> by_cases hy : target e ∈ box r <;>
    simp [coupling,exterior,internal,hx,hy]

theorem coupling_le (r : ℕ) (hb : 0 ≤ β) {b : Site → ℝ} (h : ∀ x, |b x| ≤ 1)
    (e : LatticeBond) : |coupling r β b e| ≤ β := by
  have he (x : Site) : |exterior r b x| ≤ 1 := by
    unfold exterior
    split
    · simp
    · exact h x
  rw [coupling,abs_mul,abs_mul,abs_of_nonneg hb]
  exact mul_le_of_le_one_right hb ((mul_le_of_le_one_right (abs_nonneg _) (he _)).trans (he _))

theorem weight_eq (r : ℕ) (β : ℝ) (b : Site → ℝ) (η : BoxConfig r) :
    boxExteriorWeight r β b η = boltzmann (bonds r) (term r) (coupling r β b) η := by
  rw [boxExteriorWeight_eq_bonds,boltzmann,bonds,incident_box,Finset.mul_sum]
  apply congrArg Real.exp
  refine Finset.sum_congr rfl fun e _ => ?_
  change β * (boxExteriorSpin r b η e.1 * boxExteriorSpin r b η (target e)) = _
  rw [exterior_spin,exterior_spin,coupling,term,monomial_add]
  ring

theorem expectation_eq (r : ℕ) (β : ℝ) (b : Site → ℝ) (p : Index r) :
    boxExteriorExpectation r β b (monomial p) =
      expectation (bonds r) (term r) (coupling r β b) p := by
  simp only [boxExteriorExpectation,expectation,numerator,weight_eq,monomial_zero,mul_one,
    mul_comm (monomial p _)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
end
