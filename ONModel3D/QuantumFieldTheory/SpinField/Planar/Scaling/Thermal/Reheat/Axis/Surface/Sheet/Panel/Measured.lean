module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Panel.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Measure.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Dual.Projection

/-! Write the likelihood of a moving panel using fixed Gaussian
coordinates. This gives measurability in all heights at once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Screen

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open NonGaussian Equator.Window.Ramp
open Budget.Trial Budget.Plan.Measurable
open Stress.Fixed.Construction.Mesh.Root.Pulse
open scoped ENNReal

variable {β : ℝ} {ν : Channel.State} {U J P Q W : Finset Site} {X : ℝ}

/-- Replace the changing precision labels by fixed reference Gaussian
coordinates in the entropy integral. There are no additional bits. -/
theorem still_expense (hν : ResamplesWindow β U ν) (hj : J ⊆ U) (hw : W ⊆ U)
    (X : ℝ) (v : Site → ℝ) :
    Register.expense (Panel.mk W v) ν X J =
      ∫ p, Real.log (Detect.Window.Ramp.Budget.Trial.Magnetic.density β ν X U J (∅ ∪ tags W v) ∅ (still W p)) *
        Detect.Window.Ramp.Budget.Trial.Magnetic.density β ν X U J (∅ ∪ tags W v) ∅ (still W p) ∂Magnetic.base := by
  have hd : ∀ j ∈ (∅ : Finset White.Tag) ∪ tags W v, j.1 ∈ U := by
    rw [empty_union]
    intro j h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact hw hz
  have ha : ∀ j ∈ (∅ : Finset Magnetic.Tag), j.2.1 ⊆ U := fun _ h => (notMem_empty _ h).elim
  have hn : ∀ j ∈ (∅ : Finset White.Tag), j.1 ∉ W := fun _ h => (notMem_empty _ h).elim
  have h := Detect.Window.Ramp.Budget.Trial.Magnetic.law_density X hν hj hd ha (Subset.refl _)
  have he := h.compute.trans (h.formula _ h.meas h.use)
  simp only [Magnetic.labels, Magnetic.fresh, image_empty, union_empty, Magnetic.old_cost,
    Real.exp_log (Detect.Window.Ramp.Budget.Trial.Magnetic.density_pos ..)] at he
  have hm := Detect.Window.Ramp.Budget.Trial.Magnetic.measurable_density (β := β) ν X U J (∅ ∪ tags W v) ∅
  refine Eq.trans ?_ (he.trans (integral_still (J := J) (A := ∅) (v := v) hn
    (hm.log.mul hm) ?_))
  · rw [empty_union]
    rfl
  intro p q h₁ h₂ h₃
  dsimp only
  rw [Detect.Window.Ramp.Budget.Trial.Magnetic.density_on (β := β) ν X J hd ha p q h₁ h₂ h₃]

variable {E : Type} [MeasurableSpace E] {v : E → Site → ℝ}

theorem measurable_expense (hν : ResamplesWindow β U ν) (hj : J ⊆ U) (hw : W ⊆ U)
    (hv : ∀ z ∈ W, Measurable fun t => v t z) (X : ℝ) :
    Measurable fun t => Register.expense (Panel.mk W (v t)) ν X J := by
  have hn : ∀ j ∈ (∅ : Finset White.Tag), j.1 ∉ W := fun _ h => (notMem_empty _ h).elim
  have h := Detect.Window.Ramp.Budget.Plan.Measurable.measurable_moving (β := β) ν X U J hn ∅ hv
  simp_rw [still_expense hν hj hw]
  exact ((h.log.mul h).stronglyMeasurable.integral_prod_right' (ν := Magnetic.base)).measurable

theorem measurable_cost (hν : ResamplesWindow β U ν)
    (hp : P ⊆ U) (hq : Q ⊆ U) (hj : J ⊆ U) (hw : W ⊆ U)
    (hv : ∀ z ∈ W, Measurable fun t => v t z) (X : ℝ) :
    Measurable fun t => ENNReal.ofReal
      (cmi (White.H ν X) (truth P) (truth J ∪ (Panel.mk W (v t)).read) (truth Q)) := by
  have h (S : Finset Site) (hs : S ⊆ U) := measurable_expense hν hs hw hv X
  simp_rw [Register.cost_formula]
  exact ((((h _ (union_subset (union_subset hj hq) hp)).add (h _ hj)).sub
    (h _ (union_subset hj hq))).sub (h _ (union_subset hj hp))).ennreal_ofReal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Screen
end
