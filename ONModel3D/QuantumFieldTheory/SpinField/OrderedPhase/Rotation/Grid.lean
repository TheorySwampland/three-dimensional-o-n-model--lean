module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WardSample

/-! In displacement coordinates, the common location and the difference
of two sites are discretized separately. Both cells have volume R⁻³. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Rotation

open Critical (RealTest)
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (translationSite latticePoint norm_latticePoint_translationSite_sub_le
    tendsto_latticePoint_translationSite)

def index (r : Scale) : Point 2 → Site := translationSite r.val⁻¹

def snap (r : Scale) (x : Point 2) : Point 2 := samplePoint r (index r x)

def gridKernel (K : Site → ℝ) (r : Scale) (z : Point 2) : ℝ := r.val * K (index r z)

def averaged (f g : RealTest) (z : Point 2) : ℝ := ∫ x, f x * g (x + z)

def gridAverage (r : Scale) (f g : RealTest) (z : Point 2) : ℝ :=
  ∫ x, f (snap r x) * g (snap r x + snap r z)

theorem measurable_index (r : Scale) : Measurable (index r) :=
  Critical.measurable_translationSite (Spectral.spacing r)

theorem measurable_snap (r : Scale) : Measurable (snap r) :=
  (measurable_of_countable (samplePoint r)).comp (measurable_index r)

theorem measurable_gridKernel (K : Site → ℝ) (r : Scale) : Measurable (gridKernel K r) :=
  measurable_const.mul ((measurable_of_countable K).comp (measurable_index r))

theorem measurable_gridAverage (r : Scale) (f g : RealTest) : Measurable (gridAverage r f g) := by
  let F (y : Site) := ∫ x, f (snap r x) * g (snap r x + samplePoint r y)
  exact (measurable_of_countable F).comp (measurable_index r)

theorem snap_near (r : Scale) (x : Point 2) : ‖snap r x - x‖ ≤ r.val⁻¹ := by
  rw [snap,samplePoint_eq_latticePoint]
  exact norm_latticePoint_translationSite_sub_le (inv_pos.mpr r.property) x

theorem tendsto_snap {R : ℕ → Scale} (hR : Tendsto R atTop atTop) (x : Point 2) :
    Tendsto (fun n => snap (R n) x) atTop (𝓝 x) := by
  simp only [snap,index,samplePoint_eq_latticePoint]
  exact tendsto_latticePoint_translationSite (a := fun n => (R n).val⁻¹)
    ⟨fun n => inv_pos.mpr (R n).property,Spectral.vanishing_spacing hR⟩ x

theorem eventually_fine {R : ℕ → Scale} (hR : Tendsto R atTop atTop) :
    ∀ᶠ n in atTop, (R n).val⁻¹ ≤ 1 := by
  have ht : Tendsto (fun n => (R n).val⁻¹) atTop (𝓝 0) := Spectral.vanishing_spacing hR
  exact ht.eventually (ge_mem_nhds zero_lt_one)

end Rotation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
