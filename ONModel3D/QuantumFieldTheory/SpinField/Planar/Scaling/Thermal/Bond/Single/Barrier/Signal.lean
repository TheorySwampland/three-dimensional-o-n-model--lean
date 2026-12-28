module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Predict.Noise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Gaussian.Mismatch

/-! Read any bounded white posterior on the finite table of its actual
panel, retaining its joint distribution with all original spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier

open StatisticalMechanics MeasureTheory
open Equator.Window.Ramp
open Budget.Trial Budget.Trial.Magnetic
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Report.White.Predict
  (Coord label collect vector noisy measurable_collect sample_noise measurable_noisy)

variable {Y : Panel}

def tags (Y : Panel) : Finset White.Tag := Y.support.image fun i => (i, Y.weight i)

theorem labels (Y : Panel) : White.labels ∅ (tags Y) = Y.read := by
  simp [White.labels, truth, Panel.read, tags, Finset.image_image, Function.comp_def]

def restore (Y : Panel) (σ : Channel.Field) (w : Report.Gaussian.Table (Coord Y)) : Sample :=
  ((σ, fun j => if h : j.1 ∈ Y.support then fun i => w (⟨j.1,h⟩,i) else 0), fun _ _ => false)

theorem measurable_restore (Y : Panel) (σ : Channel.Field) : Measurable (restore Y σ) := by
  refine (measurable_const.prodMk (Measurable.of_eval fun j => ?_)).prodMk measurable_const
  by_cases h : j.1 ∈ Y.support
  · simp only [dite_eq_left h]
    exact Measurable.of_eval fun _ => measurable_pi_apply _
  simp only [dite_eq_right h]
  exact measurable_const

theorem through (σ : Channel.Field) {R : Sample → ℝ} (hr : Test R 1)
    (ho : On ∅ (tags Y) ∅ R) :
    ∃ q : Report.Gaussian.Table (Coord Y) → ℝ, Test q 1 ∧ ∀ p : Sample, R p = q (collect Y p.1) := by
  refine ⟨_, hr.comp (measurable_restore Y σ), fun p => ho _ _ (by simp) ?_ (by simp)⟩
  intro j hj
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
  simp [restore,hi,collect,label]
  rfl

theorem signal (ν : Channel.State) (X : ℝ) (Y : Panel)
    {G : Channel.Field → Report.Gaussian.Table (Coord Y) → ℝ} {c : ℝ}
    (hg : Test G.uncurry c) :
    (∫ p, G p.1.1 (collect Y p.1) ∂Magnetic.law ν X ∅) =
      ∫ σ, ∫ w, G σ (w + vector X Y σ) ∂Report.Gaussian.law (Coord Y) ∂ν.toMeasure := by
  let μ := ν.toMeasure.prod (Report.Gaussian.law (Coord Y))
  let h (p : Channel.Field × Report.Gaussian.Table (Coord Y)) := G p.1 (noisy X Y p)
  let g (p : White.Sample) := G p.1 (collect Y p)
  have hh : Test h c := hg.comp (measurable_fst.prodMk (measurable_noisy X Y))
  have hm : Test g c := hg.comp (measurable_fst.prodMk (measurable_collect Y))
  have hp := (MeasurePreserving.id ν.toMeasure).prod (sample_noise (label Y))
  rw [law_empty, integral_fun_fst g, probReal_univ, one_smul, White.law, integral_map
    (White.measurable_record X).aemeasurable hm.1.aestronglyMeasurable]
  refine Eq.trans ?_ (integral_prod h (hh.integrable μ))
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hh.1.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun p => congrArg (G p.1) ?_)
  exact funext fun i => add_comm _ _

theorem spins (ν : Channel.State) (X : ℝ) {G : Channel.Field → ℝ} {c : ℝ} (hg : Test G c) :
    (∫ p, G p.1.1 ∂Magnetic.law ν X ∅) = ∫ σ, G σ ∂ν.toMeasure := by
  let g (p : White.Sample) := G p.1
  have hm : Test g c := hg.comp measurable_fst
  rw [law_empty, integral_fun_fst g, probReal_univ, one_smul, White.law, integral_map
    (White.measurable_record X).aemeasurable hm.1.aestronglyMeasurable]
  exact (integral_fun_fst G).trans (by rw [probReal_univ,one_smul])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier
end
