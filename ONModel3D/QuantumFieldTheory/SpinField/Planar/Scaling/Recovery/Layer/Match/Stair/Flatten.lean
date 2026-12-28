module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Stair.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Stair.Multiplier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Flattening the odd tiling turns the coarse sum of constant
block averages into one exact magnetic reading with a staircase
weight. All normalizing factors are retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Stair

open MeasureTheory StatisticalMechanics Critical
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale
open Stress.Fixed.Construction.Mesh.Root.Block
open Band.Tree (grid combine width_combine child child_mem)
open Letter (Sensor)
open Letter.Bump (unit scale_pos)
local notation "Ω" => SpinConfiguration 2

def flat (ν : State) (l : ℕ) : Site → ℝ := fun _ => unit ν l 1

def stencil (m : ℕ) (f : RealTest) (k : Site) := f (point m k) / (width m:ℝ)^3

def window (ν : State) (l : ℕ) (f : RealTest) (x : Site) := unit ν l 1 * f (point l x)

def field (ν : State) (o : Site) (l : ℕ) (f : RealTest) (j : Fin 2)
    (i : Site) (σ : Ω) := magnetic (box l) (window ν l f) j (shift (center o l i) σ)

theorem continuous_field (ν : State) (o : Site) (l : ℕ) (f : RealTest) (j : Fin 2)
    (i : Site) : Continuous (field ν o l f j i) :=
  ((VectorTest.magnetic _ _).continuous j).comp (continuous_shift _)

theorem box_sum (m l : ℕ) (f : Site → ℝ) :
    (∑ x ∈ box (combine m l), f x) =
      ∑ k ∈ box m, ∑ d ∈ box l, f (width l • k + d) := by
  have h := Fintype.sum_equiv (grid m l)
    (fun p => f (width l • p.1.val + p.2.val)) (fun j => f j.val) (fun _ => rfl)
  rw [Fintype.sum_prod_type] at h
  rw [← Finset.sum_coe_sort _ f,← h]
  rw [← Finset.sum_coe_sort (box m) (fun k => ∑ d ∈ box l, f (width l • k + d))]
  exact Finset.sum_congr rfl fun k _ =>
    Finset.sum_coe_sort (box l) (fun d => f (width l • k.val + d))

theorem index_add (l : ℕ) (k : Site) {d : Site} (hd : d ∈ box l) :
    index 0 l (width l • k + d) = k :=
  mem_tile.mp (child_mem l k ⟨d,hd⟩)

theorem volume {ν : State} (g : IsFreeBoundaryState NonGaussian.betaChi ν)
    (l m : ℕ) (z : ℝ) :
    z * unit ν l 1 / (width m:ℝ)^3 =
      multiplier ν m l z * unit ν (combine m l) 1 := by
  have h := scale_pos g (combine m l)
  rw [unit_eq,unit_eq,multiplier,width_combine,Nat.cast_mul,mul_pow]
  field_simp

def stair (ν : State) (l m : ℕ) (f : RealTest) (x : Site) :=
  unit ν (combine m l) 1 * f (point m (index 0 l x))

theorem flatten {ν : State} (g : IsFreeBoundaryState NonGaussian.betaChi ν)
    (o : Site) (l m : ℕ) (z : ℝ) (f : RealTest) (j : Fin 2) (i : Site) (σ : Ω) :
    Draw.target o l m (flat ν l) z (stencil m f) j i σ =
      multiplier ν m l z * magnetic (box (combine m l)) (stair ν l m f) j
        (shift (center o (combine m l) i) σ) := by
  rw [Draw.target,coarse,blend,magnetic_apply,box_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [place,magnetic_apply,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [stair,index_add l k hd,flat,stencil]
  simp only [shift,center,add_assoc]
  have h := volume g l m z
  linear_combination f (point m k) * (σ (o + (width (combine m l) • i +
    (width l • k + d)))).val j * h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Stair
end
