module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Average
import Mathlib.Tactic.Linarith

/-! For an increasing family of conditions use a fixed remote
observer. Its total charge controls the range of a single measurable
monotone function on the curvature parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Hinge

open Strong.Opening
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {x Ω : H} {U N R D X Y Z P Q B : VonNeumannAlgebra H} {C : ℝ}

open Set

def clipped (u : ℝ) := max (-12) (min 12 u)

theorem clipped_mem (u : ℝ) : clipped u ∈ Icc (-12:ℝ) 12 :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem clipped_eq {u : ℝ} (hu : u ∈ Icc (-12:ℝ) 12) : clipped u = u := by
  rw [clipped,min_eq_right hu.2,max_eq_right hu.1]

structure Increasing (x : H) (A : ℝ → VonNeumannAlgebra H) (Z : VonNeumannAlgebra H)
    (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  remote : Approximable Z
  mono : MonotoneOn A (Icc (-12) 12)
  apart : Apart (A 12) Z
  full : chargeAt x (A (-12)) (A 12) Z ≤ ENNReal.ofReal C

def reading (x : H) (A : ℝ → VonNeumannAlgebra H) (Z : VonNeumannAlgebra H) (u : ℝ) :=
  (chargeAt x (A (-12)) (A (clipped u)) Z).toReal

namespace Increasing

variable {A : ℝ → VonNeumannAlgebra H} {u σ : ℝ}
    (g : Increasing x A Z C)

include g

theorem disjoint (u : ℝ) (hu : u ∈ Icc (-12:ℝ) 12) : Apart (A u) Z :=
  g.apart.mono (g.mono hu ⟨by norm_num,le_rfl⟩ hu.2) le_rfl

theorem bound (hx : ‖x‖ = 1) (hu : u ∈ Icc (-12:ℝ) 12) :
    chargeAt x (A (-12)) (A u) Z ≤ ENNReal.ofReal C :=
  (chargeAt_le_of_interval hx le_rfl (g.mono hu ⟨by norm_num,le_rfl⟩ hu.2)
    (g.disjoint _ ⟨le_rfl,by norm_num⟩) g.apart).trans g.full

theorem price (hx : ‖x‖ = 1) (u : ℝ) : reading x A Z u ≤ C :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top (g.bound hx (clipped_mem u))).trans_eq
    (ENNReal.toReal_ofReal g.nonneg)

theorem monotone (hx : ‖x‖ = 1) : Monotone (reading x A Z) := by
  intro s t h
  have hc : clipped s ≤ clipped t := max_le_max le_rfl (min_le_min le_rfl h)
  have ht := clipped_mem t
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (g.bound hx ht))
    (chargeAt_le_of_interval hx le_rfl (g.mono (clipped_mem s) ht hc)
      (g.disjoint _ ⟨le_rfl,by norm_num⟩) (g.disjoint _ ht))

theorem forward (v : Vacuum x) (hu : u ∈ zone) (hs : σ ∈ Icc (0:ℝ) 1)
    (hy : Approximable Y) (hd : A u ≤ D) (hq : join D X ≤ join (A u) Z)
    (ha : Apart (A u) Y) (hr : Y ≤ A (u+σ)) :
    chargeAt x D (join D X) Y ≤
      ENNReal.ofReal (reading x A Z (u+σ) - reading x A Z u) := by
  have hu' : u ∈ Icc (-12:ℝ) 12 := by constructor <;> linarith only [hu.1,hu.2]
  have hr' : u+σ ∈ Icc (-12:ℝ) 12 := by constructor <;> linarith only [hu.1,hu.2,hs.1,hs.2]
  have hi := g.mono hu' hr' (le_add_of_nonneg_right hs.1)
  refine (extend v hy g.remote hd hq (g.disjoint _ hr') ha hr hi).trans ?_
  rw [reading,reading,clipped_eq hu',clipped_eq hr']
  exact (increment v g.remote (g.mono ⟨le_rfl,by norm_num⟩ hu' hu'.1) hi
    (g.disjoint _ hr') (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (g.bound v.unit hr'))).le

end Increasing
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Hinge
end
