module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Endpoint.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Distance.Image
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Measurable

/-! # Variation as a measurable function of the reporting plan

The parameters can vary over an arbitrary measurable space. Both
positions and sensor values may move with the parameters. Only the
inclusion of labels is kept fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Trim

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram

open Height.Endpoint
open NonGaussian Posterior ProbabilityTheory

variable {Ω I J : Type} [MeasurableSpace Ω] [Fintype I] [Fintype J]
    {T : Ω → Grid.Table I} {U : Ω → Grid.Table J} {M L : ℝ} {n : ℕ}

omit [Fintype I] in
theorem fixed_signal (h : Grid.MeasurablePlan M T) (x : Ω) (u : I × Fin 2) :
    Measurable ((T x).signal u) :=
  (h.signal u).comp measurable_prodMk_left

omit [Fintype I] in
theorem fixed_velocity (h : Grid.MeasurablePlan M T) (x : Ω) (i : I) (b : Axis) (c : Fin 2) :
    Measurable ((T x).velocity i b c) :=
  (h.velocity i b c).comp measurable_prodMk_left

theorem measurable_joint (ν : Grid.Law) (h : Grid.MeasurablePlan M T)
    (i : Fin n → I) (b : Fin n → Axis) {q : Ω → Sample I} (hq : Measurable q) :
    Measurable fun x => Cluster.joint ν (T x).signal (T x).velocity (observed (T x) (q x)) i b := by
  have hy : Measurable fun x => observed (T x) (q x) :=
    Measurable.of_eval fun u => ((h.signal u).comp (measurable_id.prodMk hq.fst)).add
      ((measurable_pi_apply u).comp hq.snd)
  have ht : Measurable fun p : Ω × SpinConfiguration 2 =>
      Cluster.tuple (T p.1).signal (T p.1).velocity i b p.2 :=
    Measurable.of_eval fun k => Measurable.of_eval fun c =>
      (h.signal (i k,c)).prodMk (h.velocity (i k) (b k) c)
  exact Height.Distance.image_measurable (S := fun x => (T x).signal)
    (P := fun _ => ν) (Kernel.const _ ν.toMeasure) (fun _ => rfl)
    h.signal hy (F := fun x => Cluster.tuple (T x).signal (T x).velocity i b) ht

theorem variation_test (ν : Grid.Law) (e : J ↪ I) (hT : Grid.MeasurablePlan M T)
    (hU : Grid.MeasurablePlan L U) (i : Fin n → J) (b : Fin n → Axis) :
    Gap.Report.Test (fun x => variation (T x) (U x) e ν i b) 2 := by
  let P (p : Ω × Sample I) := Cluster.joint ν (T p.1).signal (T p.1).velocity
    (observed (T p.1) p.2) (e ∘ i) b
  let Q (p : Ω × Sample I) := Cluster.joint ν (U p.1).signal (U p.1).velocity
    (observed (U p.1) (restrict e p.2)) i b
  have hp : Measurable P := measurable_joint ν (hT.comp measurable_fst)
    (e ∘ i) b measurable_snd
  have hq : Measurable Q := measurable_joint ν (hU.comp measurable_fst)
    i b ((preserving_restrict ν e).measurable.comp measurable_snd)
  let κ : Kernel (Ω × Sample I) (Cluster.Data n) := ⟨P,hp⟩
  let η : Kernel (Ω × Sample I) (Cluster.Data n) := ⟨Q,hq⟩
  have : IsMarkovKernel κ := ⟨fun p => Cluster.joint_probability ν
    (fixed_signal hT p.1) (fixed_velocity hT p.1) _ _ _⟩
  have : IsMarkovKernel η := ⟨fun p => Cluster.joint_probability ν
    (fixed_signal hU p.1) (fixed_velocity hU p.1) _ _ _⟩
  let μ := ν.toMeasure.prod (Grid.noise I)
  have hv := Gap.Report.variation_test κ η
  exact ⟨(hv.1.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable,
    fun x => (hv.comp (measurable_prodMk_left (x := x))).mean μ⟩

theorem measurable_variation (ν : Grid.Law) (e : J ↪ I) (hT : Grid.MeasurablePlan M T)
    (hU : Grid.MeasurablePlan L U) (i : Fin n → J) (b : Fin n → Axis) :
    Measurable (fun x => variation (T x) (U x) e ν i b) :=
  (variation_test ν e hT hU i b).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Trim
end
