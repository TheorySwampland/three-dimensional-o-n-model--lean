module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Cluster.Flip
import Mathlib.Tactic.FinCases

/-! # Invariance of the two-color internal likelihood -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Cluster

open NonGaussian Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap.Arm
open StatisticalMechanics StatisticalMechanics.PhaseDiagram MeasureTheory
open LayerBridge.Twist (graphWeight)
open WallGate
open Classical

variable {A U B Ω : Finset Site} {ω : BondState A} {i : Fin 2} {x y : Site}

open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Uncolored (value coord probability)
open XY.Current (internalBonds mem_internal)
variable (o : ↥Ω)

theorem coord_flip (U : Finset Site) (ω : BondState A) (u v : ↥Ω → Bool)
    (a : ↥Ω → Circle) (i : Fin 2) (j : ↥Ω) :
    coord i (flip (q o U ω 0) (q o U ω 1) u v a j) =
      coord i (a j) * sign ((if i = 0 then u else v) (q o U ω i j)) := by
  fin_cases i
  · exact turn_re _ _ _
  exact turn_im _ _ _

theorem value_abs (U : Finset Site) (ω : BondState A) (u v : ↥Ω → Bool)
    (a : ↥Ω → Circle) (i : Fin 2) (e : LatticeBond) :
    |value o (flip (q o U ω 0) (q o U ω 1) u v a) i e| = |value o a i e| := by
  have hs (b : Bool) : |sign b| = 1 := by cases b <;> simp [sign]
  simp only [value,coord_flip,abs_mul,hs,mul_one]

theorem value_open (ha : A ⊆ Ω) (U : Finset Site) (u v : ↥Ω → Bool)
    (a : ↥Ω → Circle) (e : ↥(internalBonds A)) (he : ω i e = true) :
    value o (flip (q o U ω 0) (q o U ω 1) u v a) i e.val = value o a i e.val := by
  obtain ⟨hx,hy⟩ := mem_internal.mp e.property
  have hc : connected ω i e.val.1 (target e.val) := Relation.EqvGen.rel _ _ ⟨e,he,rfl,rfl⟩
  have hq : q o U ω i (WallGate.index o e.val.1) =
      q o U ω i (WallGate.index o (target e.val)) := by
    rw [q,Uncolored.lift_index o _ (ha hx),Uncolored.lift_index o _ (ha hy),root_eq hc]
  have hs (b : Bool) : sign b * sign b = 1 := by cases b <;> simp [sign]
  rw [value,coord_flip,coord_flip,hq,mul_mul_mul_comm,hs,mul_one]
  rfl

theorem edge (ha : A ⊆ Ω) (U : Finset Site) (ω : BondState A) (u v : ↥Ω → Bool)
    (a : ↥Ω → Circle) (i : Fin 2) (e : ↥(internalBonds A)) :
    let z := flip (q o U ω 0) (q o U ω 1) u v a
    probability (ω i e) (value o z i e.val) * Real.exp (betaChi * value o z i e.val) =
    probability (ω i e) (value o a i e.val) * Real.exp (betaChi * value o a i e.val) := by
  dsimp only
  cases he : ω i e
  · have hw (t : ℝ) : probability false t * Real.exp (betaChi * t) =
        Real.exp (betaChi * (0 - |t|)) := by simpa using Uncolored.closed_weight 0 t
    rw [hw,hw,value_abs]
  rw [value_open o ha U u v a e he]

theorem inner_flip (ha : A ⊆ Ω) (U : Finset Site) (ω : BondState A) (u v : ↥Ω → Bool)
    (a : ↥Ω → Circle) :
    inner o ω (flip (q o U ω 0) (q o U ω 1) u v a) = inner o ω a := by
  simp only [inner,Uncolored.likelihood_product o ha (Finset.Subset.refl Ω)]
  refine Finset.prod_congr rfl fun e _ => ?_
  have he (p q r s : ℝ) :
      p * (q * Real.exp (betaChi * (r + s))) =
      (p * Real.exp (betaChi * r)) * (q * Real.exp (betaChi * s)) := by
    rw [mul_add,Real.exp_add]
    ac_rfl
  rw [he,he,edge o ha,edge o ha]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Cluster
end
