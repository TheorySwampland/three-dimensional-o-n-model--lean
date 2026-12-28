module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Realize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Resample

/-! The Gibbs prediction on the square is a genuine matrix element.
It remains meaningful for bounded Hilbert-space operators without
a pointwise kernel representative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical

open FixedCenter.Large.Projection (lift inner_lift)
open NonGaussian (betaChi)
open Wall (Observable predict vacuum)
open Mixing (reflection)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open scoped InnerProductSpace Topology

namespace Square

abbrev Space (h : ℕ) := Plane ↥(square h)
abbrev Map (h : ℕ) := Space h →L[ℝ] Space h

def column (h : ℕ) : C(SpinConfiguration 2,Test ↥(square h)) :=
  ContinuousMap.curry ⟨fun z => amplitude (cube h) (energy h)
    (overwrite (embed h) (project h z.1) z.2),by
      have hp : Continuous (project h) := continuous_pi fun x => continuous_apply x.val
      have hu : Continuous (amplitude (cube h) (energy h)) :=
        ((continuous_energy h).comp (continuous_fold (cube h))).sqrt
      exact hu.comp ((continuous_write (embed h)).comp
        ((hp.comp continuous_fst).prodMk continuous_snd))⟩

theorem column_pos (h : ℕ) (σ : SpinConfiguration 2) (x : Config ↥(square h)) :
    0 < column h σ x := amplitude_positive _ (energy_pos h) _

def density (h : ℕ) : C(SpinConfiguration 2,Test ↥(square h)) :=
  ContinuousMap.curry ⟨fun z => QFTModel.ONModel3D.weight betaChi (square h)
    (fun t => (z.1 t).val) z.2, by
      apply continuous_weight_param continuous_const _ continuous_snd
      exact continuous_pi fun t =>
        continuous_subtypeVal.comp ((continuous_apply t).comp continuous_fst)⟩

def row (h : ℕ) : C(SpinConfiguration 2,Test ↥(square h)) :=
  ContinuousMap.curry ⟨fun z => density h z.1 z.2 / column h z.1 z.2,
    (by fun_prop : Continuous (fun z : SpinConfiguration 2 × Config ↥(square h) =>
      density h z.1 z.2)).div (by fun_prop) (fun z => (column_pos h z.1 z.2).ne')⟩

def mass (h : ℕ) : Observable :=
  ⟨fun σ => ∫ x, density h σ x ∂prior ↥(square h),
    continuous_integral (f := fun σ x => density h σ x) (by unfold uncurry; fun_prop)⟩

theorem mass_pos (h : ℕ) (σ : SpinConfiguration 2) :
    0 < mass h σ := partition_pos betaChi (square h) (fun t => (σ t).val)

variable {h : ℕ}

def wall (T : Map h) : Observable :=
  ⟨fun σ => ⟪T (lift (column h σ)),lift (row h σ)⟫_ℝ / mass h σ,
    ((T.continuous.comp (lift.continuous.comp (column h).continuous)).inner
      (lift.continuous.comp (row h).continuous)).div (mass h).continuous
        (fun σ => (mass_pos h σ).ne')⟩

theorem read_fill (K : Kernel ↥(square h)) (σ : SpinConfiguration 2)
    (x : Config ↥(square h)) :
    read h K (fillRegion (square h) σ x) = K.act (column h σ) x / column h σ x := by
  change cut (cube h) (embed h) (energy h) K
    (project h (fillRegion (square h) σ x)) = _
  have hy : overwrite (embed h) (project h σ) x ∘ embed h = x :=
    funext (fun i => overwrite_at (embed h) _ _ i)
  rw [project_fill,cut,hy]
  simp_rw [write_write]
  rfl

theorem prediction_eq {T : Map h} {K : Kernel ↥(square h)} (hT : Implements K T) :
    predict (square h) (read h K) = wall T := by
  apply ContinuousMap.ext
  intro σ
  have him : ⟪T (lift (column h σ)),lift (row h σ)⟫_ℝ =
      ∫ x, K.act (column h σ) x * row h σ x ∂prior ↥(square h) := by
    rw [hT (column h σ),inner_lift]
    rfl
  change (∫ x, read h K (fillRegion (square h) σ x) * density h σ x
      ∂prior ↥(square h)) / mass h σ =
    ⟪T (lift (column h σ)),lift (row h σ)⟫_ℝ / mass h σ
  rw [him]
  refine congrArg (· / mass h σ) (integral_congr_ae (.of_forall fun x => ?_))
  change read h K (fillRegion (square h) σ x) * density h σ x =
    K.act (column h σ) x * (density h σ x / column h σ x)
  rw [read_fill,div_mul_eq_mul_div,mul_div_assoc]

theorem raw_eq {T : Map h} {K : Kernel ↥(square h)} (hT : Implements K T)
    (hh : 1 ≤ h) {p : ℕ} (hp : 2*h < p) :
    reflection (read h K) (read h K) p = reflection (wall T) (wall T) p := by
  rw [reflected hh hp (read_depends hh K),prediction_eq hT]

end Square

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive
end
