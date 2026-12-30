module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Laplace.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Realization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Finite.Atom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.SlabMeshSquare
import Mathlib.Tactic.Ring

/-! The exponentials of fixed smooth nonnegative windows converge in
mean square on the given coupling. Their second moments converge by
the ordinary field-law limit for partition functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Laplace

open Critical Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Prior.Volume (Config)
open Collision (UnitFn Window adjust)
open Recovery.Plane (Realization)
open Sphere.Probe (partition partition_mesh partition_map field_add continuous_field sum_window)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure Config} {Q : FieldLaw 2} {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : UnitFn} {a : ℕ → Spacing} {c : Spacing} {f : RealTest}

def sampleAt (d : Spacing) (i : Site) : QFTInfra.Foundation.Point 2 := fun k => d.val * (i k : ℝ)

def coefficient (z : UnitFn) (d : Spacing) (f : RealTest) (i : Site) :=
  f (sampleAt d i) * Mesh.dose z d

def window (S : LatticeFamily) (z : UnitFn) (d : Spacing) (f : RealTest) (σ : Config) :=
  Recovery.Strong.Mesh.field S z d σ (componentTest 0 f)

theorem reads_window (hS : IsRawField S) (z : UnitFn) (d : Spacing) (hf : HasCompactSupport ⇑f) :
    ReadsSum (coefficient z d f) (window S z d f) := by
  obtain ⟨R,hR⟩ := OrderedPhase.exists_sample_box (inverseMesh d) f hf
  filter_upwards [eventually_subset_box (box R)] with n hn
  funext σ
  have he := ((lattice_scaled hS z d).2 σ (componentTest 0 f)).unique
    (hasSum_sum_of_ne_finset_zero (s := box n) fun x hx => by
      have hz := hR x (fun h => hx (hn h))
      rw [samplePoint_inverseMesh] at hz
      rw [inner_componentTest,hz,zero_mul,mul_zero])
  refine he.trans (Finset.sum_congr rfl fun i _ => ?_)
  simp only [inner_componentTest,coefficient,Mesh.dose]
  rw [show sampleAt d i = fun k => d.val * (i k : ℝ) from rfl]
  ring

theorem window_add (S : LatticeFamily) (z : UnitFn) (d : Spacing) (f g : RealTest) (σ : Config) :
    window S z d (f+g) σ = window S z d f σ + window S z d g σ :=
  field_add f g _

theorem square_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : HasFieldLimit atTop (fun j => law ν S (adjust c z) (a j))
      (Q.map fun ω => c.val • ω)) (hf : Window f) :
    Tendsto (fun j => ∫ σ, Real.exp (window S (adjust c z) (a j) f σ +
      window S (adjust c z) (a j) f σ) ∂ν.toMeasure) atTop
      (𝓝 (∫ ω, Real.exp (value c.val f ω + value c.val f ω) ∂Q.toMeasure)) := by
  have h := partition_mesh hl (fun j => FirstZero.law_regular hν hS _ (a j)) (sum_window hf hf)
  rw [partition_map] at h
  have he (ω : Field 2) : (c.val • ω) (componentTest 0 (f+f)) =
      value c.val f ω + value c.val f ω := field_add f f _
  simp only [he] at h
  refine h.congr fun j => ?_
  rw [partition,law,ProbabilityMeasure.toMeasure_map,integral_map
    (lattice_scaled hS (adjust c z) (a j)).1.aemeasurable (continuous_field _).rexp.aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun σ => congrArg Real.exp (field_add f f _))

theorem window_mem (hS : IsRawField S) (ν : ProbabilityMeasure Config) (z : UnitFn) (d : Spacing)
    (hf : Window f) : MemLp (fun σ => Real.exp (window S z d f σ)) 2 ν.toMeasure := by
  have hc := (reads_window hS z d hf.1).continuous.rexp
  obtain ⟨M,hm⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact MemLp.of_bound hc.aestronglyMeasurable M (.of_forall fun σ => hm σ trivial)

theorem pull_integral {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {g : Ω → Ω'} (h : MeasurePreserving g P P')
    {f : Ω' → ℝ} (hf : Measurable f) : (∫ ω, f (g ω) ∂P) = ∫ ω, f ω ∂P' := by
  have he := integral_map (μ := P) h.measurable.aemeasurable hf.aestronglyMeasurable
  rw [h.map_eq] at he
  exact he.symm

theorem smooth (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : HasFieldLimit atTop (fun j => law ν S (adjust c z) (a j))
      (Q.map fun ω => c.val • ω)) (hf : Window f)
    (hm : MemLp (fun ω => Real.exp (value c.val f ω)) 2 Q.toMeasure) :
    Tendsto (fun j => ∫ ξ, (Real.exp (window S (adjust c z) (a j) f (π j ξ)) -
      Real.exp (value c.val f (G ξ)))^2 ∂ρ) atTop (𝓝 0) := by
  let X := fun j ξ => Real.exp (window S (adjust c z) (a j) f (π j ξ))
  let Y := fun ξ => Real.exp (value c.val f (G ξ))
  have hX (j) : MemLp (X j) 2 ρ := (window_mem hS ν _ _ hf).comp_measurePreserving (r.mesh j)
  have hY : MemLp Y 2 ρ := hm.comp_measurePreserving r.field
  have he : Tendsto (fun j => ∫ ξ, X j ξ ^ 2 ∂ρ) atTop (𝓝 (∫ ξ, Y ξ ^ 2 ∂ρ)) := by
    have hh := square_limit hν hS hl hf
    have hc := (value_measurable c.val f)
    have hy := pull_integral r.field (f := fun ω =>
      Real.exp (value c.val f ω + value c.val f ω)) (hc.add hc).exp
    simp only [Y,sq,← Real.exp_add,hy]
    refine hh.congr fun j => ?_
    have hj := (reads_window hS (adjust c z) (a j) hf.1).continuous.measurable
    simp only [X,← Real.exp_add]
    exact (pull_integral (r.mesh j) (f := fun σ =>
      Real.exp (window S (adjust c z) (a j) f σ + window S (adjust c z) (a j) f σ)) (hj.add hj).exp).symm
  refine tendsto_of_subseq_tendsto fun i hi => ?_
  obtain ⟨j,hj,h⟩ := ((r.limit (componentTest 0 f)).comp hi).exists_seq_tendsto_ae
  have ht := hi.comp hj.tendsto_atTop
  refine ⟨j,Rigid.Special.Axis.Margin.integral_sq_sub_tendsto
    (u := fun n => X (i (j n))) (fun _ => hX _) hY ?_ (he.comp ht)⟩
  refine tendstoInMeasure_of_tendsto_ae (fun n => (hX _).aestronglyMeasurable) ?_
  filter_upwards [h] with ξ hξ
  refine (hξ.const_mul c.val).rexp.congr fun n => ?_
  simp only [Function.comp_apply,X,window,Recovery.Strong.Mesh.field,adjust,
    _root_.smul_apply,smul_eq_mul,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Laplace
end
