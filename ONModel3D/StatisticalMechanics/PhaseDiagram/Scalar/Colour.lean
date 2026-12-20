module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Four
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Plus
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Free

/-! Common notation for positive and free boundary boxes,
scalar-phase/README.md, sections 1–2. Only the positive box has exterior
couplings. Both laws are compared on the same interior probes. -/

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

abbrev Colour := Bool

def bound (b : Colour) : ℝ := if b then 1 else 0

def state (b : Colour) (β : ℝ) : State := if b then plus β else free β

def vol (b : Colour) (β : ℝ) (r : ℕ) : State :=
  volumeLaw β (box r) (fun _ => bound b • (spinEquiv true).val) (fun _ => spinEquiv true)

def strength (b : Colour) (r : ℕ) (β : ℝ) : LatticeBond → ℝ :=
  coupling r β (fun _ => bound b)

theorem strength_true (r : ℕ) (β : ℝ) :
    strength true r β = fun _ => β := funext (coupling_plus r β)

theorem strength_false (r : ℕ) (β : ℝ) :
    strength false r β = fun e => if internal r e then β else 0 := funext (coupling_free r β)

variable {r : ℕ} {β : ℝ}

theorem strength_nonneg (b : Colour) (hb : 0 ≤ β) (e : LatticeBond) :
    0 ≤ strength b r β e := by
  cases b
  · rw [strength_false]
    exact ite_nonneg hb le_rfl
  · rw [strength_true]
    exact hb

theorem state_stationary (b : Colour) (hb : 0 ≤ β) : IsTranslationInvariant (state b β) := by
  cases b
  · exact free_stationary hb
  · exact plus_stationary hb

theorem state_gibbs (b : Colour) (hb : 0 ≤ β) : IsGibbsState β (state b β) := by
  cases b
  · exact free_gibbs hb
  · exact plus_gibbs hb

theorem tendsto_vol (b : Colour) (hb : 0 ≤ β) :
    Tendsto (vol b β) atTop (𝓝 (state b β)) := by
  cases b
  · have he : vol false β = fun r => volumeLaw β (box r) 0 (fun _ => spinEquiv true) := by
      funext r
      unfold vol
      rw [show bound false = 0 from rfl,zero_smul]
      rfl
    rw [he]
    exact tendsto_free hb
  · have he : vol true β = plusLaw β := by
      funext r
      unfold vol
      rw [show bound true = 1 from rfl,one_smul]
      rfl
    rw [he]
    exact tendsto_plus hb

theorem vol_integral (b : Colour) (r : ℕ) (β : ℝ) (F : Test) :
    readings (vol b β r) F =
      (∑ η : BoxConfig r, F (fillRegion (box r) (fun _ => spinEquiv true)
        (patternEquiv (box r) η)) * boltzmann (bonds r) (term r) (strength b r β) η) /
        numerator (bonds r) (term r) (strength b r β) 0 := by
  rw [readings,vol,integral_volumeLaw,finiteExpectation_box]
  have h : (bound b • (spinEquiv true).val) 0 = bound b := by
    rw [PiLp.smul_apply,smul_eq_mul,spinEquiv_apply,ite_eq_left rfl,mul_one]
  simp only [h,boxExteriorExpectation,weight_eq,strength,numerator,monomial_zero,mul_one]

theorem vol_monomial (b : Colour) (r : ℕ) (β : ℝ) (F : Test) (p : Index r)
    (h : ∀ η : BoxConfig r, F (fillRegion (box r) (fun _ => spinEquiv true)
      (patternEquiv (box r) η)) = monomial p η) :
    readings (vol b β r) F = expectation (bonds r) (term r) (strength b r β) p := by
  rw [vol_integral,expectation]
  exact congrArg (· / _) (Finset.sum_congr rfl fun η _ => by rw [h,mul_comm])

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
end
