module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer.Seed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Arm
import Mathlib.Tactic.Linarith

/-! The centered two-window observable and its interior Gibbs update.
The support is read on the first lattice layer outside the update box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Start

open Critical MeasureTheory Filter NonGaussian
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTInfra.Foundation
open Thermal.Bond.Single.Outer (seed seed_windows)
open Thermal.Bond.Single.Germ
open scoped Topology InnerProductSpace

variable {ν : Thermal.Bond.State} {S : LatticeFamily} {f : RealTest}
    {Q : FieldLaw 2} {u : ℕ → ℕ} {s : ℕ}

open Critical.Interaction
open Stress.Fixed.Construction
open StatisticalMechanics.Stiffness

def raw (ν : Thermal.Bond.State) (hS : IsRawField S) (f : RealTest) {s : ℕ} (hs : 0 < s) :=
  Thermal.Infrared.center ν (Thermal.Infrared.sample hS (probeUnit ν S f) (reciprocal s hs) seed)

def bounded (ν : Thermal.Bond.State) (hS : IsRawField S) (f : RealTest) {s : ℕ} (hs : 0 < s) :
    Thermal.Bond.Observable :=
  ⟨_,continuous_resample betaChi (box (s/4)) (raw ν hS f hs)⟩

theorem raw_inner (hS : IsRawField S) (ν : Thermal.Bond.State) (f : RealTest) (hs : 0 < s)
    (h : 8 ≤ s) : DependsOn (raw ν hS f hs) (box (s/4) : Set Site) := by
  intro σ τ he
  simp only [raw,Thermal.Infrared.center,ContinuousMap.sub_apply,ContinuousMap.const_apply]
  congr 1
  refine Thermal.Infrared.sample_congr hS _ _ seed (fun x hx => seed_windows.near _ ?_)
  rw [← one_smul ℝ (ConstructiveQFT.Model.Ising3D.ScalingLimit.latticePoint _ _),
    ← inv_one,Thermal.Infrared.scaled_norm hs one_pos,mul_one,inv_mul_eq_div,
    lt_div_iff₀ (Nat.cast_pos.mpr hs)]
  have hd := lt_of_not_ge fun hh => hx (he x (mem_box_norm.mpr hh))
  have hδ : (s:ℝ) < 4 * ↑(s/4 : ℕ) + 4 := by exact_mod_cast (by omega : s < 4*(s/4)+4)
  linarith [show (1:ℝ) ≤ ↑(s/4 : ℕ) by exact_mod_cast (by omega : 1 ≤ s/4)]

theorem raw_local (hS : IsRawField S) (ν : Thermal.Bond.State) (f : RealTest) (hs : 0 < s)
    (h : 8 ≤ s) : DependsOn (raw ν hS f hs) (box s : Set Site) :=
  fun _ _ he => raw_inner hS ν f hs h fun x hx => he x
    (mem_box_norm.mpr ((mem_box_norm.mp hx).trans (Nat.cast_le.mpr (Nat.div_le_self ..))))

theorem bounded_local (hS : IsRawField S) (ν : Thermal.Bond.State) (f : RealTest) (hs : 0 < s)
    (h : 8 ≤ s) : DependsOn (bounded ν hS f hs) (box s : Set Site) := by
  obtain ⟨g,hg⟩ := Decouple.exists_observe (raw_inner hS ν f hs h)
  have hu := Window.dependsOn_resample betaChi (Finset.Subset.refl _) g
  rw [hg] at hu
  exact fun _ _ he => hu fun x hx => he x (mem_box_norm.mpr
    ((mem_box_norm.mp (Activation.neighborhood_box _ (Finset.mem_sdiff.mp hx).1)).trans
      (Nat.cast_le.mpr (by omega))))

theorem pair_eq (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (f : RealTest)
    (hs : 0 < s) (_h : 8 ≤ s) (F : Thermal.Bond.Observable)
    (hF : DependsOn F (box s : Set Site)ᶜ) :
    (∫ σ, bounded ν hS f hs σ * F σ ∂ν.toMeasure) =
      ∫ σ, raw ν hS f hs σ * F σ ∂ν.toMeasure := by
  refine (Thermal.Bond.exterior_pair hν (box (s/4)) (raw ν hS f hs) F ?_).symm
  intro σ η
  apply hF
  intro x hx
  have hi : x ∉ box (s/4) := fun hi => hx
    (mem_box_norm.mpr ((mem_box_norm.mp hi).trans (Nat.cast_le.mpr (Nat.div_le_self ..))))
  simp only [fillRegion,dite_eq_right hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Start
end
