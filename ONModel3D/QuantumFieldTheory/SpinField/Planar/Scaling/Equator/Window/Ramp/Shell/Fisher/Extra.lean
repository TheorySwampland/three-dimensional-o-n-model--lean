module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Reread
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Mixture

/-! Measurable gains of the actual posterior refinement. The signal
mask may vary in time and the old magnetic prefix stays fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher

open MeasureTheory Finset StatisticalMechanics ProbabilityTheory
open Budget.Trial Budget.Trial.Magnetic
open LayerBridge.Exterior (read continuous_read)
open Stress.Fixed.Construction.Posterior.Precision (risk)
open scoped ENNReal

variable {U J P Q : Finset Site} {D : Finset White.Tag} {A : Finset Tag}
    (ν : Channel.State) (X : ℝ) {K : Type} [Fintype K]

theorem measurable_angle (U J : Finset Site) (D : Finset White.Tag)
    (A : Finset Tag) (P : Finset Site) :
    Measurable (fun p => (angleLaw ν X U J D A p P).toMeasure) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  change Measurable fun p => Magnetic.reading ν X U J D A p P s
  simp only [Magnetic.reading, Measure.map_apply (continuous_read P).measurable hs]
  exact (stateKernel ν X U J D A).measurable_coe ((continuous_read P).measurable hs)

def more (U J P : Finset Site) (D : Finset White.Tag) (A : Finset Tag)
    (Y : K → Channel.Field → ℝ) (u v : K → ℝ) (p : Sample) (t : ℝ) (i : K) :=
  extra (state ν X U J D A p) (angleLaw ν X U J D A p P)
    (refined ν X U J D A p P) Y u v t i

theorem more_nonneg (U J P : Finset Site) (D : Finset White.Tag) (A : Finset Tag)
    (Y : K → Channel.Field → ℝ) (u v : K → ℝ) (p : Sample) (t : ℝ) (i : K) :
    0 ≤ more ν X U J P D A Y u v p t i :=
  integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _

theorem more_risk (J : Finset Site) (hp : P ⊆ U) (D : Finset White.Tag) (A : Finset Tag)
    {Y : K → Channel.Field → ℝ} (hy : ∀ j, Continuous (Y j)) (u v : K → ℝ)
    (p : Sample) (t : ℝ) (i : K) :
    more ν X U J P D A Y u v p t i =
      risk (state ν X U J D A p) (curve Y u v t) (Y i) -
        ∫ e, risk (refined ν X U J D A p P e) (curve Y u v t) (Y i)
          ∂(angleLaw ν X U J D A p P).toMeasure :=
  integral_gain _ _ _ (refined_measurable ..)
    (fun j => continuous_const.mul (hy j)) (hy i) (mixture ν X D A p hp).symm

theorem measurable_more (J : Finset Site) (hp : P ⊆ U) (D : Finset White.Tag)
    (A : Finset Tag) {Y : K → Channel.Field → ℝ} (hy : ∀ j, Continuous (Y j))
    (u v : K → ℝ) (i : K) :
    Measurable (fun q : ℝ × Sample => more ν X U J P D A Y u v q.2 q.1 i) := by
  let H := ℝ × Sample
  let E := Pattern 2 P
  let κ : Kernel H E := ⟨fun q => (angleLaw ν X U J D A q.2 P).toMeasure,
    (measurable_angle ..).comp measurable_snd⟩
  have hk : IsMarkovKernel κ := ⟨fun q => (angleLaw ν X U J D A q.2 P).property⟩
  have hr : Measurable fun q : H × E => (refined ν X U J D A q.1.2 P q.2).toMeasure :=
    (state_measurable ..).comp ((measurable_fill P).comp
      (measurable_fst.snd.prodMk measurable_snd))
  have hm : Measurable fun q : H => (state ν X U J D A q.2).toMeasure :=
    (state_measurable ..).comp measurable_snd
  have hs (j : K) : Measurable fun q : H × Channel.Field => curve Y u v q.1.1 j q.2 :=
    (((continuous_apply j).comp (amplitude_continuous u v)).measurable.comp
      measurable_fst.fst).mul ((hy j).measurable.comp measurable_snd)
  have ht (j : K) :
      Measurable fun q : (H × E) × Channel.Field => curve Y u v q.1.1.1 j q.2 :=
    (hs j).comp (measurable_fst.fst.prodMk measurable_snd)
  have hg := measurable_risk _ hm (W := fun q => curve Y u v q.1) hs (hy i).measurable
  have hu := measurable_risk _ hr (W := fun q => curve Y u v q.1.1) ht (hy i).measurable
  simp_rw [more_risk ν X J hp D A hy]
  exact hg.sub (hu.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher
end
