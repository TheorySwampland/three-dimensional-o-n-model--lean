module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Grid.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Amount.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Root.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Wall

/-! Bounds for a random plan pass to its average over the private marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Nets

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Nets

section

variable {β : ℝ}

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open NonGaussian

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {M : ℝ} {r : ℕ}

theorem joint_mass_two (hν : Row β ν) (hc : N.Comparable)
    (p : Part) (b : Bool) (hr : 2 * N.reach ≤ r) (hM : ∀ b, N.depth b ≤ M)
    {μ : Grid.Law} (hμ : Grid.Input β ν r μ) :
    let Q := (N.palmLaw b).toMeasure.prod μ.toMeasure
    MemLp (mass r (N.changes W ν p b)) 2 Q ∧
      lpNorm (mass r (N.changes W ν p b)) 2 Q ≤ jointPrice N.k W * M ^ 27 := by
  obtain ⟨h,h'⟩ := (Nets.joint_mass N) W hν hc p b hr hM hμ
  refine ⟨h.mono_exponent (by norm_num),le_trans ?_ h'⟩
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono h.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Nets
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root

section

variable {β : ℝ}

open MeasureTheory

open Displacement

variable {Ξ : Type*} [MeasurableSpace Ξ] {π : Measure Ξ} [IsProbabilityMeasure π]
    {ν : Grid.Law} {r : ℕ} {H ρ : ℝ} {X : Ξ → Site → Observable}

omit [IsProbabilityMeasure π] in
theorem PlanBound.integrable (h : PlanBound β π ν r X H) {u : Site} (hu : u ∈ box r) :
    Integrable (fun p : Ξ × SpinConfiguration 2 => X p.1 u p.2) (π.prod (freeCube β r).toMeasure) := by
  apply h.free.mono' (h.measurable u hu).aestronglyMeasurable
  filter_upwards with p
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun v => |X p.1 v p.2|) (fun _ _ => abs_nonneg _) hu

theorem PlanBound.inBox (h : PlanBound β π ν r X H) (ρ : ℝ) {u : Site} (hu : u ∈ box r) :
    InBox ν r (restore π ρ X u) :=
  ⟨(mean_measurable (μ := π) (h.measurable u hu)).const_smul ρ,
    (mean_memLp (h.measurable u hu) (h.state u hu)).const_smul ρ,
    fun _ _ he => congrArg (fun x => ρ • x) (mean_dependsOn (μ := π) (h.support u hu) he)⟩

omit [IsProbabilityMeasure π] in
theorem PlanBound.integrable_restore [SFinite π] (h : PlanBound β π ν r X H) (ρ : ℝ)
    {u : Site} (hu : u ∈ box r) : Integrable (restore π ρ X u) (freeCube β r).toMeasure :=
  (h.integrable hu).integral_prod_right.smul ρ

end

section

variable {β : ℝ}

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open NonGaussian Displacement

namespace Nets
open Stress.Fixed.Construction.Mesh.Root.Nets

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {p : Part} {r : ℕ} {H : ℝ}

theorem total_difference
    (h : ∀ b, PlanBound β (N.palmLaw b).toMeasure ν r (N.changes W ν p b) H) :
    let Z := fun b => N.intensity b • mean (N.palmLaw b).toMeasure
      (fun ξ => total r (N.changes W ν p b ξ))
    total r (N.difference W ν p) = Z true - Z false := by
  rw [difference,total_sub,restored,restored,total_restore _ (h true).finite,
    total_restore _ (h false).finite]

end Nets

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root
end
