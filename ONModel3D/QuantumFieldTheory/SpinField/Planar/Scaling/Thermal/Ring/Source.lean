module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Coloured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Series

/-! Wall obstruction on the actual Gibbs extension. The critical input is
measured with the original two sources, before conditioning either of them.
Both detectors and the perturbed series use the same frames. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion

open Filter MeasureTheory NonGaussian
open Delete.Bond (Sample)
open Wall (Frame Series Geometry Detection vacuum)
open scoped Topology

variable {ι : Type*} {l : Filter ι} {B K : ℕ} {N : ι → ℕ} {f : ι → Frame Sample}
    {v : Belt Sample B K} {d b : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- Geometry and separation tests on the unheated source ensembles. -/
structure Preparation (l : Filter ι) (v : Belt Sample B K) (N : ι → ℕ)
    (f : ι → Frame Sample) (b : ℝ) : Prop where
  large : Tendsto N l atTop
  spin : v.spin = Prod.fst
  law : ∀ n, v.law n = Delete.law K (Ring.radius B K n)
  position : ∀ᶠ i in l, Geometry (f i).pair B K (N i)
  local_event : ∀ᶠ i in l, ∀ e, Delete.Bond.Local (Wall.active B K (N i) e)
    ((f i).event v (N i) b e)
  normalize : Tendsto (fun i => ∫ σ, (f i).pair.source σ ∂vacuum) l (𝓝 1)
  detect : ∀ e, Nonempty (Detection l v N f b e)

theorem Preparation.charged (h : Preparation l v N f b) (d : ℝ) :
    Charged l v N d (fun i => (f i).trial v (N i) b d) := by
  refine Wall.charged h.large ?_ h.normalize h.detect
  filter_upwards [h.position, h.local_event] with i hi he
  exact ⟨_, Delete.experiment h.spin (congrFun (h.law _) _) hi he⟩

theorem Preparation.marginal (h : Preparation l v N f b) (n : ℕ) (t : ℝ) :
    (v.law n t).toMeasure.map v.spin =
      (Ring.Lattice.state K (Ring.radius B K n) t).toMeasure := by
  rw [h.law, h.spin]
  exact Delete.Bond.map_spin _ _

/-- The two detector errors and the single-source expansion suffice on
one auxiliary filter. No convergence or positive lower bound is imposed
on the sequence of tilted partition functions. -/
theorem Preparation.excludes [l.NeBot] (h : Preparation l v N f b) {z : Cost}
    (hν : IsFreeBoundaryState betaChi ν) (hT : Tendsto (Unit.T ν) atTop atTop)
    (hp : Positive betaChi (Unit.T ν) m)
    (hs : Series l B K (Unit.T ν) N f)
    (hc : Comparisons l v N (fun i => (f i).trial v (N i) b d) z (Unit.T ν) d) :
    False := by
  apply hc.excludes hν hT hp h.large (h.charged d)
  refine (hs.frequently (b := b) (d := d) (v := v) (hT.comp h.large) h.position
    (.of_forall fun i t _ => h.marginal _ t)).mono ?_
  rintro q ⟨e, he⟩
  exact ⟨Ultrafilter.of l, inferInstance, Ultrafilter.of_le _, e, he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion
