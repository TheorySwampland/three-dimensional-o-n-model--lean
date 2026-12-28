module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Predict.Fee
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Gaussian.Trim

/-!
# Finite panels of the infinite white report
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Predict

open Critical NonGaussian MeasureTheory ProbabilityTheory InformationTheory StatisticalMechanics
open Scaling.Equator.Window
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r t : ℕ}

/-- Restriction to arbitrary distinct labels, in the requested order. -/
theorem sample_independent {I J U : Type} [Fintype I] [MeasurableSpace U]
    (μ : Measure U) [IsProbabilityMeasure μ] (e : I ↪ J) :
    MeasurePreserving (fun u : J → U => u ∘ e)
      (Measure.infinitePi (fun _ : J => μ)) (Measure.pi (fun _ : I => μ)) := by
  have hm : Measurable (fun u : J → U => u ∘ e) := Measurable.of_eval fun i =>
    measurable_pi_apply (e i)
  refine ⟨hm,?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  let a := Function.extend e s (fun _ => Set.univ)
  have ha (i : I) : a (e i) = s i := e.injective.extend_apply _ _ _
  have hp : (fun u : J → U => u ∘ e) ⁻¹' Set.pi Set.univ s =
      Set.pi (↑(Finset.univ.map e) : Set J) a := by
    ext u
    constructor
    · intro h j hj
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
      rw [ha]
      exact h i (Set.mem_univ i)
    · intro h i _
      have hx := h (e i) (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
      rwa [ha] at hx
  have he : ∀ j ∈ Finset.univ.map e, MeasurableSet (a j) := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
    rw [ha]
    exact hs i
  rw [Measure.map_apply hm (.univ_pi hs), hp, Measure.infinitePi_pi _ he, Finset.prod_map]
  exact Finset.prod_congr rfl fun i _ => by rw [ha]

theorem sample_noise {I : Type} [Fintype I] (e : I ↪ Ramp.White.Tag) :
    MeasurePreserving (fun u : Ramp.White.Tag → Ramp.Channel.Vector =>
      fun i : I × Fin 2 => u (e i.1) i.2)
      Ramp.White.noise (Gaussian.law (I × Fin 2)) := by
  have hu : MeasurePreserving (MeasurableEquiv.curry I (Fin 2) ℝ).symm
      (Measure.pi fun _ : I => FixedCenter.Five.Heat.noise (Fin 2))
      (Gaussian.law (I × Fin 2)) := by
    refine ⟨(MeasurableEquiv.curry I (Fin 2) ℝ).symm.measurable, ?_⟩
    have h := Measure.infinitePi_map_curry_symm (fun (_ : I) (_ : Fin 2) =>
      Gaussian.normal)
    simp only [Measure.infinitePi_eq_pi] at h
    exact h
  exact hu.comp (sample_independent (FixedCenter.Five.Heat.noise (Fin 2)) e)

abbrev Coord (Y : Ramp.Panel) := ↥Y.support × Fin 2

def label (Y : Ramp.Panel) : ↥Y.support ↪ Ramp.White.Tag :=
  ⟨fun i => (i.val,Y.weight i.val), fun _ _ h => Subtype.ext (Prod.mk.inj h).1⟩

def collect (Y : Ramp.Panel) (p : Ramp.White.Sample) : Gaussian.Table (Coord Y) :=
  fun i => p.2 (label Y i.1) i.2

def vector (X : ℝ) (Y : Ramp.Panel) (σ : SpinConfiguration 2) : Gaussian.Table (Coord Y) :=
  fun i => Ramp.White.signal X (label Y i.1) σ i.2

theorem measurable_collect (Y : Ramp.Panel) : Measurable (collect Y) :=
  (sample_noise (label Y)).measurable.comp measurable_snd

theorem continuous_vector (X : ℝ) (Y : Ramp.Panel) : Continuous (vector X Y) :=
  continuous_pi fun i => (continuous_apply i.2).comp (Ramp.White.continuous_signal X (label Y i.1))

theorem vector_dependsOn (X : ℝ) (Y : Ramp.Panel) :
    DependsOn (vector X Y) (Y.support : Set Site) := by
  intro σ τ h
  funext i
  change Real.sqrt (Y.weight i.1.val / X) * (σ i.1.val).val i.2 =
    Real.sqrt (Y.weight i.1.val / X) * (τ i.1.val).val i.2
  rw [h _ i.1.property]

def noisy (X : ℝ) (Y : Ramp.Panel)
    (p : SpinConfiguration 2 × Gaussian.Table (Coord Y)) :=
  p.2 + vector X Y p.1

theorem measurable_noisy (X : ℝ) (Y : Ramp.Panel) : Measurable (noisy X Y) :=
  measurable_snd.add ((continuous_vector X Y).measurable.comp measurable_fst)

theorem report_map (ν : ProbabilityMeasure (SpinConfiguration 2)) (X : ℝ) (Y : Ramp.Panel) :
    (Ramp.White.law ν X).map (collect Y) =
      (ν.toMeasure.prod (Gaussian.law (Coord Y))).map (noisy X Y) := by
  have hp := (MeasurePreserving.id ν.toMeasure).prod (sample_noise (label Y))
  rw [Ramp.White.law, Measure.map_map (measurable_collect Y) (Ramp.White.measurable_record X),
    ← hp.map_eq, Measure.map_map (measurable_noisy X Y) hp.measurable]
  refine congrArg (fun f => (ν.toMeasure.prod Ramp.White.noise).map f) ?_
  funext p i
  exact add_comm _ _

theorem report_joint (ν : ProbabilityMeasure (SpinConfiguration 2)) (X : ℝ)
    (Y : Ramp.Panel) (P : Finset Site) :
    (Ramp.White.law ν X).map (fun p => (collect Y p, LayerBridge.Exterior.read P p.1)) =
      (ν.toMeasure.prod (Gaussian.law (Coord Y))).map (fun p =>
        (noisy X Y p, LayerBridge.Exterior.read P p.1)) := by
  have hp := (MeasurePreserving.id ν.toMeasure).prod (sample_noise (label Y))
  have hr := (LayerBridge.Exterior.continuous_read (N := 2) P).measurable
  have hu : Measurable (fun p : Ramp.White.Sample =>
      (collect Y p, LayerBridge.Exterior.read P p.1)) :=
    (measurable_collect Y).prodMk (hr.comp measurable_fst)
  have hv : Measurable (fun p : SpinConfiguration 2 × Gaussian.Table (Coord Y) =>
      (noisy X Y p, LayerBridge.Exterior.read P p.1)) :=
    (measurable_noisy X Y).prodMk (hr.comp measurable_fst)
  rw [Ramp.White.law, Measure.map_map hu (Ramp.White.measurable_record X),
    ← hp.map_eq, Measure.map_map hv hp.measurable]
  refine congrArg (fun f => (ν.toMeasure.prod Ramp.White.noise).map f) ?_
  funext p
  exact Prod.ext (funext fun i => add_comm _ _) rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Predict
end
