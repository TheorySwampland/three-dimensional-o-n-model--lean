module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Definition

/-! Coordinate reflections preserve centered cubes. They form a finite
family, included in the choices at the primary maximum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed
open Detect (Row)
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge)
open Length.Weak (level level_pos level_sq)
open Heat (cosine)
open Truncate (Strong high high_nonneg)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}

abbrev Flip := Fin 3 → Bool

namespace Flip

def zero : Flip := fun _ => false

def join (g h : Flip) : Flip := fun i => xor (g i) (h i)

def act (g : Flip) (x : Site) : Site := fun i => if g i then -(x i) else x i

variable (g h : Flip) (x y : Site)

theorem zero_act : act zero x = x := by funext i; simp [act,zero]

theorem act_zero : act g 0 = 0 := by funext i; simp [act]

theorem act_join : act (join g h) x = act g (act h x) := by
  funext i
  cases hg : g i <;> cases hh : h i <;> simp [join,act,hg,hh]

theorem act_act : act g (act g x) = x := by
  funext i
  cases hg : g i <;> simp [act,hg]

theorem act_sub : act g (x-y) = act g x - act g y := by
  funext i
  cases hg : g i <;> simp [act,hg]
  abel

theorem act_add : act g (x+y) = act g x + act g y := by
  funext i
  cases hg : g i <;> simp [act,hg]
  abel

private theorem norm_le : ‖act g x‖ ≤ ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i => ?_
  cases hg : g i <;> simpa [act,hg] using norm_le_pi_norm x i

theorem norm_act : ‖act g x‖ = ‖x‖ := by
  refine (norm_le g x).antisymm ?_
  simpa only [act_act] using norm_le g (act g x)

theorem act_box (r : ℕ) : act g x ∈ box r ↔ x ∈ box r := by
  rw [mem_box_norm,norm_act,mem_box_norm]

end Flip

structure Turn (s : Sequence ν) : Prop where
  outside : ∀ k : ℕ, 1 ≤ k → ∀ᶠ i in atTop,
    s.a i ∉ box (k*s.n i) ∧ s.b i ∉ box (k*s.n i)
  bound : ∀ k : ℕ, 1 ≤ k → ∃ C > (0:ℝ), ∀ᶠ i in atTop, ∀ g : Flip,
    Strong (s.β i) 128 (Truncate.IR.response (s.law i)
      (g.act (s.a i)) (g.act (s.b i)) (s.N i)) (k*s.n i) C

def Result (ν : Collision.State) : Prop := Vanish ν Turn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local
end
