module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Velocity.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Divisor

/-! Retain a strand exactly when its first-plane terminal count response is moderate and both first-plane radii exceed the cutoff. The excluded cost keeps the exact ratios of primed and unprimed radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Retained

open Finset MeasureTheory Real
open Four.Stream (Graph Base Snapshot Profile Table)
open Rotation (rate U W)
open Velocity (radius)
open Word (floorSize)
open PhaseDiagram
open LeeYang (prior)
open Leaf (Side corner)
open scoped ENNReal NNReal ComplexConjugate Topology

variable {N : ℕ+} {V E : Type} (G : Graph N V E)

def factor (x : Snapshot N V E) (i : Side E) :=
  1 + radius G true false x i / radius G true true x i +
    radius G false false x i / radius G false true x i

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def J (u : E → ℝ) (t b s : ℝ) (x : Snapshot N V E) (i : Side E) : Prop :=
  b⁻¹ < U G u s x i ∨ radius G true true x i < floorSize t ∨ radius G false true x i < floorSize t

instance (u : E → ℝ) (t b s : ℝ) (x : Snapshot N V E) (i : Side E) :
    Decidable (J G u t b s x i) := by
  unfold J
  infer_instance

def remainder (u : E → ℝ) (t b s : ℝ) (x : Snapshot N V E) (i : Side E) :=
  if J G u t b s x i then factor G x i * U G u s x i else 0

def flag (u : E → ℝ) (t b s : ℝ) (r : Profile N V E) (i : Side E) : Prop :=
  b⁻¹ < Leaf.terminal G.u G.v (Velocity.amp G r) u s (Velocity.length r) i ∨
    Velocity.size G true true r i < floorSize t ∨ Velocity.size G false true r i < floorSize t

instance (u : E → ℝ) (t b s : ℝ) (r : Profile N V E) (i : Side E) :
    Decidable (flag G u t b s r i) := by
  unfold flag
  infer_instance

def cutoff (u : E → ℝ) (t b s : ℝ) (p k : Bool) (r : Profile N V E) (i : Side E) :=
  if flag G u t b s r i then 0 else Velocity.weight G u s p k r i

theorem flag_record (u : E → ℝ) (t b s : ℝ) (x : Snapshot N V E) (i : Side E) :
    flag G u t b s (View.record G s x) i ↔ J G u t b s x i := by
  simp only [flag, J, U, Velocity.amp_record, Velocity.length_record, Velocity.size_record]

theorem cutoff_record (u : E → ℝ) (t b s : ℝ) (p k : Bool) (x : Snapshot N V E) (i : Side E) :
    cutoff G u t b s p k (View.record G s x) i =
      if J G u t b s x i then 0 else Velocity.coeff G u s p k x i := by
  simp only [cutoff, flag_record, Velocity.weight_record]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Retained
end
