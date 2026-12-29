module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.Coupling.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.Coupling.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.Coupling.Record.Triple
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.Coupling.Fresh
import Mathlib.Tactic.Linarith

/-! Transfer the variational estimate to the actual finite labels.
The predictor depends only on the middle block of white coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel

open Critical NonGaussian Scaling MeasureTheory Filter QFTInfra.Foundation
open Scaling.Equator.Window Stress.Fixed Stress.Fixed.Construction.Displacement
open Report StatisticalMechanics UniqueCFT.Entropy
open White.Predict (Coord vector)
open Gap.Report (Test)
open scoped Topology
local notation "Ω" => SpinConfiguration 2


namespace Coupling

open Equator.Window.Ramp Finset
open Ramp.White (same base Sample)

variable {β X d : ℝ} {ν : ProbabilityMeasure Ω}
    {L R : Finset Ramp.Label} {Y : Ramp.Panel}

theorem read_uses (Y : Ramp.Panel) (q : Gaussian.Table (Coord Y) → ℝ) :
    Dual.Uses same Y.read (fun p => q (Ramp.White.panel Y p.2)) := by
  intro x y hxy
  apply congrArg q
  funext k
  have he : x.2 (k.1.val,Y.weight k.1.val) = y.2 (k.1.val,Y.weight k.1.val) :=
    hxy _ (mem_image_of_mem _ k.1.property)
  exact congrFun he k.2

private theorem extract {q : Sample → ℝ} (hq : Test q 1) (hu : Dual.Uses same Y.read q) :
    ∃ f : Gaussian.Table (Coord Y) → ℝ, Test f 1 ∧ ∀ p, q p = f (Ramp.White.panel Y p.2) := by
  obtain ⟨σ,_⟩ := (ae_of_all Ramp.White.spins (fun _ => True.intro)).exists
  let back (v : Gaussian.Table (Coord Y)) : Sample :=
    (σ,fun j k => if h : j.1 ∈ Y.support then v (⟨j.1,h⟩,k) else 0)
  have hb : Measurable back := by
    refine measurable_const.prodMk (Measurable.of_eval fun j => Measurable.of_eval fun k => ?_)
    by_cases h : j.1 ∈ Y.support
    · simp only [dite_eq_left h]
      exact measurable_pi_apply _
    · simp only [dite_eq_right h]
      exact measurable_const
  refine ⟨_,hq.comp hb,fun p => hu p _ ?_⟩
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  funext k
  simp [back,Ramp.White.panel,hi]

theorem report {E : Type} [MeasurableSpace E] (w : Refresh same base L E)
    (hν : IsFreeBoundaryState β ν) (hl : Disjoint L R) (hy : Disjoint L Y.read)
    (hd : 0 < d)
    (hc : cmi (Ramp.White.H ν X) L Y.read R ≤ d^4/8)
    {F : Sample → ℝ} (hf : Test F 1) (hu : Dual.Uses same L F) :
    ∃ q : Gaussian.Table (Coord Y) → ℝ, Test q 1 ∧ ∀ Z : Sample → ℝ,
      Test Z 1 → Dual.Uses same R Z →
      |(∫ p, Z p * F p ∂Ramp.White.law ν X) -
        ∫ p, Z p * q (Ramp.White.panel Y p.2) ∂Ramp.White.law ν X| ≤ d := by
  have hi := disjoint_union_left.mpr ⟨hy.symm,hl.symm⟩
  have hg : Dual.cost same base (Ramp.White.law ν X) (Y.read ∪ R ∪ L) +
      Dual.cost same base (Ramp.White.law ν X) Y.read - Dual.cost same base (Ramp.White.law ν X) (Y.read ∪ R) -
      Dual.cost same base (Ramp.White.law ν X) (Y.read ∪ L) ≤ d^4/8 := by
    rw [cmi,Ramp.White.H,Ramp.White.H,Ramp.White.H,Ramp.White.H] at hc
    simp only [union_assoc,union_comm L] at hc
    rw [union_assoc]
    have he := sum_union hi (f := Ramp.White.charge ν X)
    have hh := sum_union hy.symm (f := Ramp.White.charge ν X)
    rw [union_assoc] at he
    linarith only [hc,he,hh]
  obtain ⟨q,hq,he,hp⟩ := predict w (finite hν X) subset_union_left hi hd hg hf hu
  obtain ⟨f,hf,hfe⟩ := extract hq he
  refine ⟨f,hf,fun Z hz hs => ?_⟩
  simpa only [hfe] using hp Z hz (hs.mono subset_union_right)

end Coupling

open Equator.Window.Ramp
open Ramp.White (same base Sample)

private theorem spin_uses {F : Ω → ℝ} {A : Finset Site} (h : DependsOn F (A : Set Site)) :
    Dual.Uses same (truth A) (fun p => F p.1) :=
  fun x y he => by
    apply h
    exact fun i hi => he _ ((mem_truth _ _).mpr hi)

theorem reads {ν : ProbabilityMeasure Ω} {β X d : ℝ} {A B : Finset Site} {Y : Ramp.Panel}
    (hν : IsFreeBoundaryState β ν) (hab : Disjoint A B)
    (hd : 0 < d)
    (hc : cmi (Ramp.White.H ν X) (truth A) Y.read (truth B) ≤ d^4/8) :
    Reads ν X Y A B d := by
  intro F hf hs
  obtain ⟨q,hq,he⟩ := Coupling.report (X := X) (Coupling.spins B) hν
    (truth_disjoint hab.symm) (truth_read B Y) hd (by rwa [cmi_symm]) (hf.comp measurable_fst)
    (spin_uses hs)
  refine ⟨q,hq,fun Z hz hu => ?_⟩
  have hb := he _ (hz.comp measurable_fst) (spin_uses hu)
  simp only [Function.comp_apply] at hb
  rw [Ramp.White.spin_integral X ν (f := fun σ => Z σ * F σ) (hz.1.mul hf.1),record ν X Y hz hq] at hb
  exact hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel
end
