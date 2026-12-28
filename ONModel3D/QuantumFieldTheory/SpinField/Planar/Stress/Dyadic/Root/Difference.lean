module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.RawPlan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.ShiftSum

/-! The exact lattice comparison of the two scalar readings at a common
clipping width, followed by the actual internal and cubic projections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open NonGaussian

namespace Nets

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law}

def commonProbe (ν : Grid.Law) (p : Part) (b : Bool) : Observable :=
  project p (internalAverage (N.common W ν p b))

def restored (ν : Grid.Law) (p : Part) (b : Bool) : Site → Observable :=
  restore (N.palmLaw b).toMeasure (N.intensity b) (N.changes W ν p b)

def difference (ν : Grid.Law) (p : Part) : Site → Observable :=
  N.restored W ν p true - N.restored W ν p false

theorem common_bounded (hν : IsFreeBoundaryState betaChi ν) (p : Part) (b : Bool) :
    IsBoundedObservable (N.common W ν p b) := by
  have hv := Grid.Net.valid_plan W (Grid.heights N.k N.D) hν N.hk (N.length_four b) (N.depth_one b)
  exact (hv.controlled (Signal.rate_pos _)
    ((by norm_num : (1:ℝ) ≤ 2).trans (le_max_left ..)) (N.depth_one b)
    (by positivity : 0 ≤ (N.k : ℝ)^3) (N.length_pos b) p).bounded

theorem common_sub (hν : IsFreeBoundaryState betaChi ν) (p : Part) {r : ℕ} (hr : N.reach ≤ r)
    (hf : ∀ b, ∀ u ∈ box r, ∀ σ, Integrable (fun ω => N.changes W ν p b ω u σ)
      (N.palmLaw b).toMeasure) :
    N.common W ν p true - N.common W ν p false = shiftSum r (N.difference W ν p) := by
  have ht := N.insert_eq W hν p true hr (hf true)
  have hs := N.insert_eq W hν p false hr (hf false)
  rw [difference, shiftSum_sub, restored, restored, ← ht, ← hs]
  simp only [Bool.not_true,Bool.not_false]
  abel

theorem commonProbe_sub (hν : IsFreeBoundaryState betaChi ν) (p : Part) {r : ℕ}
    (hr : N.reach ≤ r)
    (hf : ∀ b, ∀ u ∈ box r, ∀ σ, Integrable (fun ω => N.changes W ν p b ω u σ)
      (N.palmLaw b).toMeasure)
    (hb : ∀ u ∈ box r, IsBoundedObservable (N.difference W ν p u)) :
    N.commonProbe W ν p true - N.commonProbe W ν p false =
      shiftSum r (projectArray p (N.difference W ν p)) := by
  have he := internalAverage_linear (N.common_bounded W hν p true)
    (N.common_bounded W hν p false) 1 (-1)
  simp only [one_smul,neg_one_smul,← sub_eq_add_neg] at he
  rw [commonProbe,commonProbe,← project_sub,← he,N.common_sub W hν p hr hf,project_shiftSum p hb]

end Nets

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
