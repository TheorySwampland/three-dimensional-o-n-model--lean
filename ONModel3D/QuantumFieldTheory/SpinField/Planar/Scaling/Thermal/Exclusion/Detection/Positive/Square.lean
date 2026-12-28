module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry

/-! The actual positive observable associated with a continuous
kernel on the integer square in the critical free lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical

open CenterPlane (boxMirror boxMirror_flip boxMirror_side boxMirror_closed reflect_mem_box weight_stitch)
open Critical.Cut (box_subset)
open NonGaussian (betaChi)
open scoped InnerProductSpace

def square (h : ℕ) : Finset Site := (box h).filter fun x => x 2 = 0

def embed (h : ℕ) : ↥(square h) ↪ ↥(box (4*(2*h))) where
  toFun x := ⟨x.val, box_subset (by omega : h ≤ 4*(2*h)) (Finset.mem_filter.mp x.property).1⟩
  inj' _ _ he := Subtype.ext (congrArg (fun x : ↥(box (4*(2*h))) => x.val) he)

def cube (h : ℕ) := boxMirror 2 (4*(2*h))

theorem fixed (h : ℕ) (x : ↥(square h)) : (cube h).flip (embed h x) = embed h x := by
  have hx : (embed h x).val 2 = 0 := (Finset.mem_filter.mp x.property).2
  exact (cube h).fixed _ (fun hv => (boxMirror_side _ _ _ |>.mp hv).ne hx.symm)
    ((boxMirror_closed _ _ _).mpr hx.ge)

def energy (h : ℕ) : Config ↥(box (4*(2*h))) → ℝ :=
  QFTModel.ONModel3D.weight betaChi (box (4*(2*h))) 0

theorem energy_pos (h : ℕ) (σ : Config ↥(box (4*(2*h)))) :
    0 < energy h σ := Real.exp_pos _

theorem continuous_energy (h : ℕ) : Continuous (energy h) :=
  continuous_weight betaChi (box (4*(2*h))) 0

def project (h : ℕ) (σ : SpinConfiguration 2) : Config ↥(box (4*(2*h))) :=
  fun p => σ p.val

def read (h : ℕ) (K : Kernel ↥(square h)) : Wall.Observable :=
  ⟨fun σ => cut (cube h) (embed h) (energy h) K (project h σ),
    (continuous_cut _ _ (continuous_energy h) (energy_pos h) K).comp
      (show Continuous (project h) from continuous_pi fun x => continuous_apply x.val)⟩

theorem read_nonneg (h : ℕ) (K : Kernel ↥(square h)) (σ : SpinConfiguration 2) :
    0 ≤ read h K σ := cut_nonneg ..

theorem first {h : ℕ} (hh : 1 ≤ h) {K : Kernel ↥(square h)} {M : ℝ} (hb : K.Bound M) :
    Stress.Fixed.prediction (read h K) (2*h) ≤ M := by
  let B := box (4*(2*h))
  have hv (η : Pattern 2 B) : project h (fillRegion B (Stress.Fixed.exterior 0) η) = η := by
    funext x
    change fillRegion B (Stress.Fixed.exterior 0) η x.val = η x
    rw [fillRegion,dite_eq_left x.property]
  rw [Delete.Source.prediction_eq (by omega) (read_nonneg h K),
    Stress.Fixed.Construction.freeCube,volumeLaw,ProbabilityMeasure.toMeasure_map,
    integral_map (continuous_fill _ _).measurable.aemeasurable (read h K).continuous.aestronglyMeasurable]
  change (∫ η, cut (cube h) (embed h) (energy h) K
    (project h (fillRegion B (Stress.Fixed.exterior 0) η)) ∂(patternLaw betaChi B 0).toMeasure) ≤ _
  simp_rw [hv]
  rw [integral_patternLaw,finiteExpectation,div_le_iff₀ (partition_pos ..)]
  exact estimate (cube h) (embed h) (fixed h) (continuous_energy h)
    (energy_pos h) (weight_stitch (N := 2) 2 (4*(2*h)) betaChi) hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive
end
