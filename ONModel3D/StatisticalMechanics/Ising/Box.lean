module

public import ONModel3D.StatisticalMechanics.Ising.Gibbs
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Magnetization
public import IsingI.Gibbs.Uniqueness

/-! Match the pinned Ising cube convention including all incoming bonds.
Transfer domination by the plus boundary to a pointwise bound for every
one-component Gibbs law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Ising

open Filter MeasureTheory
open QFTModel.ONModel3D.Ising (spinEquiv spinEquiv_apply coordinate inner_eq_mul mass)
open scoped Topology InnerProductSpace

open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (BoxConfig boxExteriorSpin boxExteriorWeight boxExteriorExpectation
    boxExteriorWeight_eq_bonds boxExteriorExpectation_one boxExteriorExpectation_zero
    plusBoxBonds mem_plusBoxBonds boxBondTarget boxExpectation localSpin
    abs_boxExteriorExpectation_spin_le_plus plusMagnetizationLimit
    tendsto_boxExpectation_plus_origin plusMagnetizationLimit_nonneg
    plusMagnetizationLimit_eq_zero_of_lt_criticalBeta criticalBeta_eq_sInf_plusMagnetizationLimit)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {β : ℝ} {r : ℕ} {x : Site} {ν : ProbabilityMeasure (SpinConfiguration 1)}

theorem inner_one (v w : SpinSpace 1) : ⟪v,w⟫_ℝ = v 0 * w 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  change (∑ i : Fin 1, w i * star (v i)) = _
  rw [Fin.sum_univ_one, star_trivial, mul_comm]
  rfl

theorem incident_box (r : ℕ) : incidentBonds (box r) = plusBoxBonds r := by
  ext e
  rw [mem_incident, mem_plusBoxBonds]
  rfl

theorem field_box (r : ℕ) (b : Site → SpinSpace 1) (η : BoxConfig r) (x : Site) :
    field (box r) b (patternEquiv (box r) η) x 0 = boxExteriorSpin r (fun y => b y 0) η x := by
  by_cases hx : x ∈ box r
  · rw [field, dite_eq_left hx]
    exact (spinEquiv_apply (η ⟨x,hx⟩)).trans
      (ConstructiveQFT.Model.Ising3D.ScalingLimit.boxExteriorSpin_of_mem hx _ η).symm
  · rw [field, dite_eq_right hx]
    exact (ConstructiveQFT.Model.Ising3D.ScalingLimit.boxExteriorSpin_of_notMem hx (fun y => b y 0) η).symm

theorem weight_box (β : ℝ) (r : ℕ) (b : Site → SpinSpace 1) (η : BoxConfig r) :
    weight β (box r) b (patternEquiv (box r) η) = boxExteriorWeight r β (fun y => b y 0) η := by
  let u := field (box r) b (patternEquiv (box r) η)
  change Real.exp (β * ∑ e ∈ incidentBonds (box r), ⟪u e.1, u (target e)⟫_ℝ) = _
  rw [boxExteriorWeight_eq_bonds, incident_box]
  simp only [inner_one, u, field_box]
  rfl

/-- Arbitrary exterior vectors include free, plus and fixed-spin boundaries. -/
theorem finiteExpectation_box (β : ℝ) (r : ℕ) (b : Site → SpinSpace 1)
    (F : Pattern 1 (box r) → ℝ) :
    finiteExpectation β (box r) b F =
      boxExteriorExpectation r β (fun x => b x 0) (fun η => F (patternEquiv (box r) η)) := by
  rw [finiteExpectation_one, boxExteriorExpectation]
  exact congrArg₂ (· / ·)
    (Finset.sum_congr rfl fun η _ =>
      congrArg (F (patternEquiv (box r) η) * ·) (weight_box β r b η))
    (Finset.sum_congr rfl fun η _ => weight_box β r b η)

theorem finiteExpectation_free (β : ℝ) (r : ℕ) (F : Pattern 1 (box r) → ℝ) :
    finiteExpectation (N := 1) β (box r) 0 F =
      Ising3D.boxExpectation r β .free (fun η => F (patternEquiv (box r) η)) := by
  rw [finiteExpectation_box]
  rfl

def siteProbe (x : Site) : C(SpinConfiguration 1, ℝ) :=
  ⟨fun σ => (σ x).val 0, (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp
    (continuous_spin 1 x)⟩

theorem resample_siteProbe (β : ℝ) (hx : x ∈ box r) (σ : SpinConfiguration 1) :
    resample β (box r) (siteProbe x) σ =
      boxExteriorExpectation r β (fun y => (σ y).val 0) (fun η => localSpin .plus η x) := by
  rw [resample, finiteExpectation_box]
  apply congrArg (boxExteriorExpectation r β (fun y => (σ y).val 0))
  funext η
  change (fillRegion (box r) σ (patternEquiv (box r) η) x).val 0 = _
  rw [fillRegion, dite_eq_left hx]
  have hi : x ∈ ConstructiveQFT.Model.Ising3D.ScalingLimit.box r := hx
  rw [localSpin, dite_eq_left hi]
  exact spinEquiv_apply _

theorem integral_siteProbe (hν : IsGibbsState β ν) (r : ℕ) (x : Site) :
    (∫ σ, siteProbe x σ ∂ν.toMeasure) =
      ∫ σ, resample β (box r) (siteProbe x) σ ∂ν.toMeasure := by
  let i : ↥({x} : Finset Site) := ⟨x,Finset.mem_singleton_self x⟩
  have hc : Continuous fun η : Pattern 1 {x} => (η i).val :=
    continuous_subtypeVal.comp (continuous_apply i)
  let G : C(Pattern 1 {x}, ℝ) :=
    ⟨fun η => (η i).val 0, (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp
      hc⟩
  exact hν (box r) {x} G

/-- The old comparison applies to the full sphere Gibbs specification
without assuming stationarity. -/
theorem abs_integral_siteProbe_le_plus (hβ : 0 ≤ β) (hν : IsGibbsState β ν)
    (hx : x ∈ box r) :
    |∫ σ, siteProbe x σ ∂ν.toMeasure| ≤
      boxExpectation r β .plus (fun η => localSpin .plus η x) := by
  rw [integral_siteProbe hν r x, ← Real.norm_eq_abs]
  have h (σ : SpinConfiguration 1) :
      ‖resample β (box r) (siteProbe x) σ‖ ≤
        boxExpectation r β .plus (fun η => localSpin .plus η x) := by
    rw [Real.norm_eq_abs, resample_siteProbe β hx]
    exact abs_boxExteriorExpectation_spin_le_plus r hβ (fun y => (σ y).val 0)
      (fun y _ => (abs_coordinate (σ y)).le) x hx
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
    (μ := ν.toMeasure) (Eventually.of_forall h)

/-- The plus cube is a volume law with constant exterior spin. -/
def plusLaw (β : ℝ) (r : ℕ) : ProbabilityMeasure (SpinConfiguration 1) :=
  volumeLaw β (box r) (fun _ => (spinEquiv true).val) (fun _ => spinEquiv true)

theorem plusLaw_integral (β : ℝ) (hx : x ∈ box r) :
    (∫ σ, siteProbe x σ ∂(plusLaw β r).toMeasure) =
      boxExpectation r β .plus (fun η => localSpin .plus η x) := by
  rw [plusLaw, integral_volumeLaw]
  change resample β (box r) (siteProbe x) (fun _ => spinEquiv true) = _
  rw [resample_siteProbe β hx]
  simp only [spinEquiv_apply, ite_true, boxExteriorExpectation_one]

theorem origin_mem_box (r : ℕ) : (0 : Site) ∈ box r := by
  simp [box, Fintype.mem_piFinset]

theorem tendsto_plusLaw_origin (hβ : 0 ≤ β) :
    Tendsto (fun r => ∫ σ, siteProbe 0 σ ∂(plusLaw β r).toMeasure) atTop
      (𝓝 (plusMagnetizationLimit β)) := by
  simp only [plusLaw_integral β (origin_mem_box _)]
  exact tendsto_boxExpectation_plus_origin hβ

end QFTModel.ONModel3D.StatisticalMechanics.Ising
end
