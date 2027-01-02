module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Field.Floor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Field.Kernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The stencil order is exactly the survey index order. Preserve both the
unrounded center and the corresponding magnetic reference unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData

open Critical Filter Reference
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Stress.Geometry (radius_smul)
open QFTInfra.Foundation (Point radius Config)
open Network.Diagram (radius_triangle radius_distance_comm)
open Seed (Stencil)
open Letter.Period.Magnetic.Short (snap)
open Selection.Return.Local.Smooth (sites)
open Survey (Index)
open scoped Classical Topology

variable {m j n g : ℕ} {x y : Point 2} {D R C ε : ℝ}

open Critical.Interaction (Kernel)
open Stress (magneticExtension)
open Network.Flow (Frame)
open Network.Flow.Mark (Book)

namespace Layout

variable (s : Stencil n) (m j : ℕ)

def route : Index (s.order m j) ≃ Fin n := finCongr List.length_ofFn

def position : Index (s.order m j) → Point 2 :=
  fun i => (width m:ℝ)^j • s.x (route s m j i)

def size : Index (s.order m j) → ℝ :=
  fun i => (width m:ℝ)^j * (s.d (route s m j i)).val

theorem entry (i : Index (s.order m j)) :
    (s.order m j).get i =
      (sites (snap m j s.x) (route s m j i),⌊size s m j i⌋₊,s.c (route s m j i)) :=
  List.get_ofFn (fun i : Fin n =>
    (sites (snap m j s.x) i,⌊(width m:ℝ)^j*(s.d i).val⌋₊,s.c i)) i

theorem rounded (i : Index (s.order m j)) :
    radius (position s m j i - center ((s.order m j).get i)) ≤ 2 := by
  rw [entry]
  exact floor_center s _ m j

theorem floor (i : Index (s.order m j)) : ((s.order m j).get i).2.1 = ⌊size s m j i⌋₊ := by
  rw [entry]

theorem size_pos (i : Index (s.order m j)) : 0 < size s m j i :=
  mul_pos (pow_pos (by exact_mod_cast width_pos m) _) (s.d _).property

theorem distinct (hi : Function.Injective s.x) : Function.Injective (position s m j) := by
  have hp : 0 < (width m:ℝ)^j := pow_pos (by exact_mod_cast width_pos m) _
  intro i k h
  exact (route s m j).injective (hi (smul_right_injective _ hp.ne' h))

theorem apart (hs : s.Separate ε) (i k : Index (s.order m j)) (h : i ≠ k) :
    ε * (size s m j i + size s m j k) < radius (position s m j i - position s m j k) := by
  have hp : 0 < (width m:ℝ)^j := pow_pos (by exact_mod_cast width_pos m) _
  rw [position,position,← smul_sub,radius_smul hp.le]
  exact lt_of_eq_of_lt (by unfold size; ring)
    (mul_lt_mul_of_pos_left (hs _ _ ((route s m j).injective.ne h)) hp)

theorem realized {k : Kernel 2} {δ : ℝ}
    (hk : (magneticExtension k).IsConformal (fun _ => δ)) (hi : Function.Injective s.x) :
    weightedKernel k δ (fun i => ((s.order m j).get i).2.2)
      (size s m j) (position s m j) =
      weightedKernel k δ s.c (fun i => (s.d i).val) s.x := by
  have hp : 0 < (width m:ℝ)^j := pow_pos (by exact_mod_cast width_pos m) _
  have he : (fun i => ((s.order m j).get i).2.2) = s.c ∘ route s m j := by
    funext i
    rw [entry]
    rfl
  have hd := move_kernel hk (s.c ∘ route s m j)
    (d := (fun i => (s.d i).val) ∘ route s m j) (fun _ => (s.d _).property)
    (hi.comp (route s m j).injective) hp 0
  simp only [add_zero] at hd
  rw [he]
  exact hd.trans (reindex_kernel hk _ _ hi _)

end Layout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
