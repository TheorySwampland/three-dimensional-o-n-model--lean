module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Screen.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Cell.Local

/-! Make one model law per pair of letters. Draw two spins
independently under their own conditional marginals, then send
the prescribed panel through the original noise. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open Equator.Window Ramp
open Ramp.White (Sample same)
open NonGaussian (betaChi)
open Recovery.Relay.Label
open Thermal.Infrared.Panel.Coupling (spins)
open Recovery.Cell (information information_le measurable_local)
open Recovery.Block.Compact (Joint)
open Recovery.Block.Variation (project)
open StatisticalMechanics
open scoped Classical Topology

namespace Screen

variable {ν : ProbabilityMeasure Patch.Spin} {X d : ℝ} {U : Ramp.Panel}
    {A B D : Set Site} {I J : Type} {u : Patch.Spin → I} {v : Patch.Spin → J}
    {f : Output U × Patch.Spin → ℝ}

abbrev Noise := White.Tag → Ramp.Channel.Vector

def sensors (A : Set Site) (U : Ramp.Panel) (X : ℝ)
    (p : Patch.Spin × (Patch.Spin × Noise)) :=
  view U (White.record X (paste A (p.2.1,p.1),p.2.2))

theorem sensors_measurable (A : Set Site) (U : Ramp.Panel) (X : ℝ) :
    Measurable (sensors A U X) :=
  (view_measurable U).comp ((White.measurable_record X).comp
    (((paste_measurable A).comp (measurable_snd.fst.prodMk measurable_fst)).prodMk
      measurable_snd.snd))

def model (A : Set Site) (U : Ramp.Panel) (X : ℝ) (u : Patch.Spin → I) (v : Patch.Spin → J)
    (k : I × J) : Measure (Output U) :=
  ((cellMeasure vacuum v k.2).prod ((cellMeasure vacuum u k.1).prod White.noise)).map
    (sensors A U X)

instance (k : I × J) : IsProbabilityMeasure (model A U X u v k) :=
  (Measure.isProbabilityMeasure_map_iff (sensors_measurable _ _ _).aemeasurable).mpr
    inferInstance

def statistic (A : Set Site) (U : Ramp.Panel) (X : ℝ) (f : Output U × Patch.Spin → ℝ)
    (q : Patch.Spin × (Patch.Spin × Patch.Spin)) :=
  ∫ w, f (sensors A U X (q.2.1,(q.1,w)),q.2.2) ∂White.noise

theorem statistic_measurable (A : Set Site) (X : ℝ) (hf : Measurable f) :
    Measurable (statistic A U X f) := by
  let F (p : (Patch.Spin × (Patch.Spin × Patch.Spin)) × Noise) :=
    f (sensors A U X (p.1.2.1,(p.1.1,p.2)),p.1.2.2)
  have hm : Measurable F := hf.comp (((sensors_measurable _ _ _).comp
    (measurable_fst.snd.fst.prodMk (measurable_fst.fst.prodMk measurable_snd))).prodMk
      measurable_fst.snd.snd)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := White.noise)).measurable

theorem statistic_bound (A : Set Site) (X : ℝ) (hb : ∀ q, |f q| ≤ 1) (q) :
    |statistic A U X f q| ≤ 1 :=
  abs_integral_le_integral_abs.trans
    ((integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (integrable_const _)
      (.of_forall fun _ => hb _)).trans_eq (by rw [integral_const,probReal_univ,one_smul]))

theorem model_integral (A : Set Site) (X : ℝ) (u : Patch.Spin → I) (v : Patch.Spin → J)
    (hf : Measurable f) (hb : ∀ q, |f q| ≤ 1) (k : I × J) (σ : Patch.Spin) :
    (∫ w, f (w,σ) ∂model A U X u v k) =
      secondAverage vacuum u v (statistic A U X f) k.1 k.2 σ := by
  let G := fun p => f (sensors A U X p,σ)
  have hm : Measurable G := hf.comp ((sensors_measurable _ _ _).prodMk measurable_const)
  let ρ := (cellMeasure vacuum u k.1).prod White.noise
  have hi : Integrable G ((cellMeasure vacuum v k.2).prod ρ) :=
    integrable_bound hm (.of_forall fun _ => hb _)
  have hj (y) : Integrable (fun q => G (y,q)) ρ :=
    integrable_bound (hm.comp (measurable_const.prodMk measurable_id)) (.of_forall fun _ => hb _)
  have he : Measurable (fun w => f (w,σ)) :=
    hf.comp (measurable_id.prodMk measurable_const)
  rw [model,integral_map (sensors_measurable _ _ _).aemeasurable he.aestronglyMeasurable]
  refine (integral_prod G hi).trans ?_
  exact integral_congr_ae (.of_forall fun y => integral_prod _ (hj y))

theorem actual_integral (A : Set Site) (X : ℝ) (ν : ProbabilityMeasure Patch.Spin)
    (hf : Measurable f) (hb : ∀ q, |f q| ≤ 1) :
    (∫ q, f q ∂observation ν X U) =
      ∫ σ, statistic A U X f (σ,(σ,σ)) ∂ν.toMeasure := by
  rw [observation,integral_map ((view_measurable _).prodMk measurable_fst).aemeasurable
    hf.aestronglyMeasurable]
  let H (p : Sample) := f (view U p,p.1)
  have hh : Stress.Fixed.Gap.Report.Test H 1 :=
    ⟨hf.comp ((view_measurable _).prodMk measurable_fst),fun _ => hb _⟩
  refine (Thermal.Infrared.Panel.by_noise ν X hh).trans ?_
  refine integral_congr_ae (.of_forall fun σ => integral_congr_ae (.of_forall fun w => ?_))
  have he : paste A (σ,σ) = σ := by funext i; simp [paste,keep]
  change f (view U (White.record X (σ,w)),σ) = f (sensors A U X (σ,(σ,w)),σ)
  simp only [sensors,he]

end Screen

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward
end
