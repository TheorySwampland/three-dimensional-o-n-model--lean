module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Product
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.FreeTranslation

/-!
# Embedding a free XY subvolume

The ambient angles live on all of the larger volume. A zero coupling
is used whenever a bond leaves the smaller region.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist MeasureTheory Filter NonGaussian
open scoped Topology

variable {D Ω S T : Finset Site}

/-- A set of sites in the ambient graph. -/
def region (Ω S : Finset Site) : Finset ↥Ω :=
  Finset.univ.filter fun x => x.val ∈ S

@[simp] theorem mem_region {i : ↥Ω} : i ∈ region Ω S ↔ i.val ∈ S := by simp [region]

theorem region_mono (h : S ⊆ T) : region Ω S ⊆ region Ω T :=
  fun _ hi => mem_region.mpr (h (mem_region.mp hi))

theorem region_union (Ω S T : Finset Site) :
    region Ω (S ∪ T) = region Ω S ∪ region Ω T := by
  ext i
  simp

theorem region_inter (Ω S T : Finset Site) :
    region Ω (S ∩ T) = region Ω S ∩ region Ω T := by
  ext i
  simp

theorem region_disjoint (h : Disjoint S T) : Disjoint (region Ω S) (region Ω T) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ =>
    Finset.disjoint_left.mp h (mem_region.mp h₁) (mem_region.mp h₂)

/-- Endpoints outside the ambient volume are arbitrary because their
bonds have zero coupling. -/
def index (o : ↥Ω) (x : Site) : ↥Ω := if h : x ∈ Ω then ⟨x, h⟩ else o

def first (o : ↥Ω) (e : ↥(incidentBonds Ω)) : ↥Ω := index o e.val.1

def last (o : ↥Ω) (e : ↥(incidentBonds Ω)) : ↥Ω := index o (target e.val)

/-- Free graph on D, integrated in the variables of the ambient volume. -/
def induced (β : ℝ) (o : ↥Ω) (D : Finset Site) : (↥Ω → Circle) → ℝ :=
  graphWeight (first o) (last o) (XY.freeCoupling β D Ω)

theorem endpoints {β : ℝ} (h : D ⊆ Ω) {e : ↥(incidentBonds Ω)}
    (he : XY.freeCoupling β D Ω e ≠ 0) (o : ↥Ω) :
    first o e ∈ region Ω D ∧ last o e ∈ region Ω D := by
  have hm : e.val.1 ∈ D ∧ target e.val ∈ D :=
    of_not_not fun hn => he (ite_eq_right hn)
  simpa only [mem_region, first, last, index, dite_eq_left (h hm.1), dite_eq_left (h hm.2)]
    using hm

theorem induced_depends (β : ℝ) (o : ↥Ω) (h : D ⊆ Ω) (z w : ↥Ω → Circle)
    (he : ∀ i ∈ region Ω D, z i = w i) : induced β o D z = induced β o D w :=
  graphWeight_congr _ _ _ fun _ hn =>
    ⟨he _ (endpoints h hn o).1, he _ (endpoints h hn o).2⟩

theorem induced_weight (β : ℝ) (o : ↥Ω) (h : D ⊆ Ω) (η : Pattern 2 Ω) :
    induced β o D (XY.points ↥Ω η) =
      ONModel3D.weight β D 0 (Finset.restrict₂ (π := fun _ => Spin 2) h η) := by
  rw [XY.free_weight β h, induced, graphWeight, XY.angleWeight]
  apply congrArg Real.exp
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : e.val.1 ∈ D ∧ target e.val ∈ D
  · simp only [first, last, index, XY.bondCharge, XY.inside, dite_eq_left (h he.1),
      dite_eq_left (h he.2), Pi.one_apply, mul_one]
    rfl
  · simp only [XY.freeCoupling, ite_eq_right he, zero_mul]

/-- Read a lattice observable on the ambient angles. -/
def sample (Ω : Finset Site) (F : Observable) (z : ↥Ω → Circle) : ℝ :=
  F (fillRegion Ω (exterior 0) ((XY.points ↥Ω).symm z))

theorem continuous_sample {F : Observable} (hf : Continuous F) : Continuous (sample Ω F) :=
  hf.comp ((continuous_fill Ω (exterior 0)).comp (XY.points ↥Ω).symm.continuous)

theorem sample_depends {F : Observable} (hs : S ⊆ Ω) (hf : DependsOn F (S : Set Site))
    (z w : ↥Ω → Circle) (he : ∀ i ∈ region Ω S, z i = w i) :
    sample Ω F z = sample Ω F w := by
  apply hf
  intro x hx
  rw [fillRegion, fillRegion, dite_eq_left (hs hx), dite_eq_left (hs hx)]
  exact congrArg XY.point.symm (he ⟨x, hs hx⟩ (mem_region.mpr hx))

theorem sample_eq {F : Observable} (h : D ⊆ Ω) (hf : DependsOn F (D : Set Site))
    (η : Pattern 2 Ω) :
    sample Ω F (XY.points ↥Ω η) =
      F (fillRegion D (exterior 0) (Finset.restrict₂ (π := fun _ => Spin 2) h η)) := by
  rw [sample, Homeomorph.symm_apply_apply]
  apply hf
  intro x hx
  rw [fillRegion, fillRegion, dite_eq_left (h hx), dite_eq_left (show x ∈ D from hx)]
  rfl

theorem average_induced (β : ℝ) (o : ↥Ω) (h : D ⊆ Ω) {F : Observable}
    (hc : Continuous F) (hf : DependsOn F (D : Set Site)) :
    Twist.average (induced β o D) (sample Ω F) =
      ∫ σ, F σ ∂(volumeLaw β D 0 (exterior 0)).toMeasure := by
  have he (G : (↥Ω → Circle) → ℝ) :=
    (XY.points_preserving ↥Ω).integral_comp (XY.points ↥Ω).measurableEmbedding G
  have hw := continuous_weight (N := 2) β D 0
  have hi : Continuous fun η =>
      F (fillRegion D (exterior 0) η) * ONModel3D.weight β D 0 η :=
    (hc.comp (continuous_fill D (exterior 0))).mul hw
  change _ = ∫ σ, (⟨F, hc⟩ : C(SpinConfiguration 2, ℝ)) σ ∂(volumeLaw β D 0 (exterior 0)).toMeasure
  rw [integral_volumeLaw, finiteExpectation, Twist.average,
    ← he (induced β o D), ← he (fun z => sample Ω F z * induced β o D z)]
  simp only [induced_weight β o h, sample_eq h hf]
  exact congrArg₂ (· / ·) (XY.integral_restrict_reference h hi)
    (XY.integral_restrict_reference h hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate
end
