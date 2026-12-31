module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Polynomial.Defect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Valid
import Mathlib.Tactic.Abel

/-! Truncated rows and fields use one common scalar parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Polynomial

open Filter Finset Reference
open Meet.Reading (positive)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open Jet (Field Law source point curve layers)
open Reverse (Row)
open Update.Power (Pair)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m s N : ℕ} {K : Channel (width m) A} {κ : ℝ} {q : ℕ → Letters A}
    {hc : Meet.Mixing.Interior K} {hκ : 0 < κ} {hq : ∀ i, Lower (q i) κ}
    {β : Group3 →* Equiv.Perm A} {Y : Jet.Field q} {F : Jet.Law A s} {i : ℕ}

def row (F : Jet.Law A s) (N : ℕ) (t : ℝ) (i : ℕ) : Reverse.Row A s :=
  ∑ n : Fin N, t^(n.val+1) • F n.val i

def field (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ)
    (Y : Jet.Field q) (N : ℕ) (t : ℝ) (i : ℕ) : Update.Layers A :=
  ∑ n : Fin N, t^(n.val+1) • layers hκ hq Y n.val i

def force (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ)
    (Y : Jet.Field q) (F : Jet.Law A s) (N : ℕ) (t : ℝ) (i : ℕ) :=
  curve (fun n => source hc hκ hq Y F n i) N t

theorem pair (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ)
    (Y : Jet.Field q) (F : Jet.Law A s) (N : ℕ) (t : ℝ) (i : ℕ) :
    (field hκ hq Y N t i,row F N t (i+1)) = curve (point hκ hq Y F i) N t := by
  apply Prod.ext <;> simp only [field,row,curve,Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,
    Prod.smul_snd,point]

theorem invariant (h : ∀ n < N, Update.Invariant β (layers hκ hq Y n i)) (t : ℝ) :
    Update.Invariant β (field hκ hq Y N t i) :=
  Jet.symmetric_sum fun n _ => Jet.symmetric_scale (h n.val n.isLt) _

theorem backward (h : ∀ n < N,
    Interior.defect hc hκ hq (F n) (layers hκ hq Y n) i = (source hc hκ hq Y F n i).2)
    (t : ℝ) : defect hc hκ (hq i) s
      (row F N t i,field hκ hq Y N t i,row F N t (i+1)) = (force hc hκ hq Y F N t i).2 := by
  have he : (row F N t i,field hκ hq Y N t i,row F N t (i+1)) =
      ∑ n : Fin N, t^(n.val+1) • (F n.val i,point hκ hq Y F i n.val) := by
    rw [pair hκ hq Y F N t i]
    apply Prod.ext <;> simp only [row,curve,Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd]
  rw [he]
  simp only [map_sum,map_smul,force,curve,Prod.snd_sum,Prod.smul_snd]
  exact sum_congr rfl fun n _ => congrArg (fun b => t^(n.val+1) • b) (h n.val n.isLt)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Polynomial
end
