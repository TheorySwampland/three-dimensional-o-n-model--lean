module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Trial.Continuity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Time.Compose
import ONModel3D.StatisticalMechanics.PhaseDiagram.IsotropicLimit

/-! First remove the angular mesh, then the periodic quotient at each fixed temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Trial

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light.Slab
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Config Row)
open Planar.Recovery.Plane.Sheet.Mirror (Gate gate reflection)
open Planar.Recovery.Plane.Sheet.Mirror.Time (translate Bounded)
open Word (Regular Period limits)
open Surface.Plane (Whole unitVector step)
open scoped Topology ComplexInnerProductSpace Matrix.Norms.L2Operator

open CenterPlane

variable (β : Length.Band)

theorem finite_integral
    {G : ℕ → Type} [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]
    (p : ∀ i, Site →+ G i) (hp : ∀ S : Finset Site, ∀ᶠ i in atTop, Set.InjOn (p i) (S : Set Site))
    {F : Config → ℂ} (hF : Measurable F)
    (hc : ∀ᵐ σ ∂(XY.freeState β).toMeasure, ContinuousAt F σ) {C : ℝ} (hb : ∀ σ, ‖F σ‖ ≤ C) :
    Tendsto (fun i => ∫ η, F (extendPeriod (p i) η) ∂(torusLaw 2 β (p i)).toMeasure)
      atTop (𝓝 (∫ σ, F σ ∂(XY.freeState β).toMeasure)) := by
  have hstate : Tendsto (fun i => torusState 2 β (p i)) atTop (𝓝 (XY.freeState β)) := by
    have hu := uniqueIsotropic_two (Surface.Plane.positive β)
    rw [XY.freeState_eq_isotropic (Surface.Plane.positive β).le hu]
    exact hu.tendsto_torus tendsto_const_nhds hp
  refine (Torus.integral_of_ae_continuousAt hstate hF hc hb).congr fun i => ?_
  rw [torusState,periodLaw,ProbabilityMeasure.toMeasure_map]
  exact integral_map (continuous_extendPeriod 2 (p i)).measurable.aemeasurable hF.aestronglyMeasurable

theorem regular_kernel {s : Finset Bit}
    (M : Matrix (Row s) (Row s) ℂ) (t : ℤ) :
    Regular (XY.freeState β) (translate t (Surface.Plane.Speed.Mirror.Assembly.kernel β M)) where
  continuous := by
    apply ae_continuousAt_translate β
    have he : ∀ᵐ σ ∂(XY.freeState β).toMeasure, ∀ i : Planar.Recovery.Plane.Sheet.Mirror.Assembly.Entry s,
        ContinuousAt (Surface.Plane.Speed.Mirror.Block.value β (gate i.1 i.2)) σ :=
      eventually_all.mpr fun i => gate_continuousAt β _
    filter_upwards [he] with σ hσ
    unfold ContinuousAt Surface.Plane.Speed.Mirror.Assembly.kernel Surface.Plane.Speed.Mirror.Assembly.expansion
    apply tendsto_finsetSum
    exact fun i _ => (hσ i).tendsto.const_mul (M i.1 i.2)
  sample p η := by
    unfold Recovery.Plane.Sheet.Mirror.Time.translate Function.comp Surface.Plane.Speed.Mirror.Assembly.kernel Surface.Plane.Speed.Mirror.Assembly.expansion
    apply tendsto_finsetSum
    exact fun i _ => (sample_gate_tendsto β Angular.canonical p
      (fun _ => Angular.read_canonical) Angular.canonical_tendsto (gate i.1 i.2) t η).const_mul
        (M i.1 i.2)

theorem regular_first {s : Finset Bit}
    (M : Matrix (Row s) (Row s) ℂ) : Regular (XY.freeState β) (Surface.Plane.Speed.Mirror.Assembly.kernel β M) := by
  simpa only [Recovery.Plane.Sheet.Mirror.Time.translate_zero] using regular_kernel β M 0

def average {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
    (p : Site →+ T) (n : ℕ) (F : Config → ℂ) : ℂ :=
  Torus.averageWith Angular.canonical (β : ℝ) p n
    (fun u => F (extendPeriod p (Angular.canonical n ∘ u)))

theorem average_at {F : Config → ℂ} (h : Regular (XY.freeState β) F) (hB : Bounded F)
    {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] (p : Site →+ T) :
    Tendsto (fun n => average β p n F) atTop
      (𝓝 (∫ η, F (extendPeriod p η) ∂(torusLaw 2 (β : ℝ) p).toMeasure)) := by
  obtain ⟨C,hC⟩ := hB
  exact Torus.averageWith_tendsto Angular.canonical (β : ℝ) p Angular.canonical_tendsto
    _ (fun _ _ => hC _) (.of_forall (h.sample p))

theorem average_span {A : Surface.Plane.Whole β →L[ℂ] Surface.Plane.Whole β}
    {n : ℕ} (a : Surface.Plane.Speed.Mirror.Time.Span β n A) (h : Regular (XY.freeState β) a.value)
    {G : ℕ → Type} [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] [∀ i, DecidableEq (G i)]
    (p : ∀ i, Site →+ G i)
    (hp : ∀ S : Finset Site, ∀ᶠ i in atTop, Set.InjOn (p i) (S : Set Site)) :
    Tendsto (fun v : ℕ × ℕ => average β (p v.1) v.2 a.value)
      (atTop.curry atTop) (𝓝 ⟪(unitVector β),A ((unitVector β))⟫) := by
  rw [← a.integral]
  obtain ⟨C,hC⟩ := a.bounded
  have hg := finite_integral β p hp (a.future.mono (observed_le 2 _) le_rfl)
    h.continuous hC
  refine Metric.tendsto_nhds.mpr fun ε hε => eventually_curry_iff.mpr ?_
  filter_upwards [Metric.tendsto_nhds.mp hg _ (half_pos hε)] with i hi
  filter_upwards [Metric.tendsto_nhds.mp (average_at β h a.bounded (p i)) _ (half_pos hε)] with n hn
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hn hi).trans_eq (add_halves ε))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Trial
end
