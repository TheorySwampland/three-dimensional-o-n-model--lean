module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Region

/-! An exterior region can extend arbitrarily far from the
annulus. Its score and the annular score are tested together on the
same untruncated lattice field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι I : Type*} {l : Filter ι} {j : ι → ℕ} {t : ℝ} {B D : ι → Set Site}
  {h : Realizes ν S p u Q} {g : I → Annulus t}
open Recovery.Smooth QFTInfra.Foundation
open Recovery (location)
open scoped BoundedContinuousFunction

variable {U : Set (Point 2)}

theorem field_limit (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hj : Tendsto j l atTop) (F : Field 2 →ᵇ ℝ) :
    Tendsto (fun i => ∫ σ, F (Window.normalized h (j i) σ) ∂vacuum) l
      (𝓝 (∫ ω, F ω ∂Q.toMeasure)) := by
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (h.limit.1.comp hj) F
  refine ht.congr fun i => ?_
  change (∫ ω, F ω ∂(law ν S (probeUnit ν S p) (Window.mesh h (j i))).toMeasure) = _
  rw [law,ProbabilityMeasure.toMeasure_map,integral_map
    ((lattice_scaled hS (probeUnit ν S p)) _).1.aemeasurable F.continuous.aestronglyMeasurable]
  exact congrArg (fun R : ProbabilityMeasure (SpinConfiguration 2) =>
    ∫ σ, F (Window.normalized h (j i) σ) ∂R.toMeasure)
      (StatisticalMechanics.free_unique hν NonGaussian.Threshold.free_at_chi)

def outside (h : Realizes ν S p u Q) (G : Decision (Exterior.Window U)) (n : ℕ) : Reading :=
  fun σ => G.read (Exterior.record U (Window.normalized h n σ))

theorem outside_valid (h : Realizes ν S p u Q) (hS : IsRawField S)
    (G : Decision (Exterior.Window U)) (n : ℕ) : Valid (outside h G n) :=
  ⟨G.measurable.comp ((Exterior.measurable_record U).comp
    ((lattice_scaled hS (probeUnit ν S p)) (Window.mesh h n)).1),
    fun _ => G.bound _⟩

theorem outside_scope (h : Realizes ν S p u Q) (hS : IsRawField S)
    (G : Decision (Exterior.Window U)) (n : ℕ) :
    DependsOn (outside h G n) (location (Window.mesh h n) ⁻¹' U) :=
  Exterior.local_lattice hS (probeUnit ν S p) (Window.mesh h n)
    (G.measurable.comp (comap_measurable (Exterior.record U)))

theorem outside_limit (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hj : Tendsto j l atTop) (g : I → Annulus t) (F : Decision I)
    (G : Decision (Exterior.Window U)) :
    Tendsto (fun i => loss vacuum ((F.pull g).lattice h (j i)) (outside h G (j i))) l
      (𝓝 (∫ ω, |F.read (readings g ω) - G.read (Exterior.record U ω)| ∂Q.toMeasure)) := by
  have hr : Continuous (readings g) := continuous_pi fun _ => continuous_eval_const _
  have hs : Continuous (Exterior.record U) := continuous_pi fun _ => continuous_eval_const _
  let T : Field 2 →ᵇ ℝ := .ofNormedAddCommGroup
    (fun ω => |F.read (readings g ω) - G.read (Exterior.record U ω)|)
      ((F.continuous.comp hr).sub (G.continuous.comp hs)).abs 1 fun ω => by
        rw [Real.norm_eq_abs,abs_abs]
        have a := F.bound (readings g ω)
        have b := G.bound (Exterior.record U ω)
        apply abs_le.mpr
        constructor <;> linarith only [a.1,a.2,b.1,b.2]
  exact field_limit h hν hS hj T

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
end
