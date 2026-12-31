module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Stream.Experiment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Local
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! The pointwise pressure experiment remains valid after
moving its potential by any offset of the smoothing box.
Every marked position still has exactly its original velocity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Translation

open Critical NonGaussian Stress.Fixed
open Selection.Observation.Estimate
open Discrete.Cover (Layout Sizes horizon box_le)
open Equator.Trace
open Ward.Stream (word soft physical extend Affine Experiment)
open Construction.Response (mesh)

variable {n N m H r M k : ℕ} {a b : Spacing} {x : Fin n → Site}
    {z y : Site} {h u w C : ℝ}

def moved (z : Site) (F : Difference.Tensor) : Difference.Tensor :=
  fun i j y => F i j (y-z)

theorem regular_shift {f : Site → ℝ} (hf : Ward.Cubic.Regular a C k f) (z : Site) :
    Ward.Cubic.Regular a C k (fun y => f (y-z)) := by
  induction k generalizing f with
  | zero => exact fun y => hf (y-z)
  | succ k ih =>
    refine ⟨fun y => hf.1 (y-z),fun v hv => ?_⟩
    have he : Ward.Cubic.increment a v (fun y => f (y-z)) =
        fun y => Ward.Cubic.increment a v f (y-z) := by
      funext y
      rw [Ward.Cubic.increment,Ward.Cubic.increment,show y+v-z = y-z+v by abel]
    rw [he]
    exact ih (hf.2 v hv)

theorem affine_shift (p : Layout m H M x) (hh : 32*m ≤ H)
    (hr : 3*r ≤ m) (hz : z ∈ box m) (b : Spacing) (k : Fin n) :
    Affine b (H/2) (x k) (moved z (soft r (word b H x))) := by
  intro i j y hy
  apply sub_eq_iff_eq_add'.mp
  refine Ward.Stream.triple_difference hr fun v hv => ?_
  have h₀ : -z ∈ box m := by rwa [mem_box_norm,norm_neg,← mem_box_norm]
  have ha : y-z+v-x k ∈ box H := by
    rw [show y-z+v-x k = y-x k+(-z)+v by abel]
    exact box_le (by omega : H/2+m+m ≤ H)
      (Construction.Displacement.add_mem (Construction.Displacement.add_mem hy h₀) hv)
  have hb : x k-z+v-x k ∈ box H := by
    rw [show x k-z+v-x k = -z+v by abel]
    exact box_le (by omega : m+m ≤ H) (Construction.Displacement.add_mem h₀ hv)
  rw [Ward.Stream.word_eq b p ha,Ward.Stream.word_eq b p hb]
  simp only [Pi.add_apply,Pi.sub_apply,Int.cast_add,Int.cast_sub]
  ring

theorem padded_shift (p : Layout m H M x) (hh : 32*m ≤ H) (hr : 3*r ≤ m)
    (hz : z ∈ box m) (b : Spacing) (i j : Fin 3) (hy : y ∉ box (3*M/4)) :
    moved z (soft r (word b H x)) i j y = 0 := by
  have hp : Layout (m+m) H M x :=
    ⟨Nat.add_pos_left p.positive _,by have := p.wide; omega,p.wide,p.outer,p.center,p.apart⟩
  refine Ward.Blur.triple_eq hr fun v hv => ?_
  have h₀ : -z ∈ box m := by rwa [mem_box_norm,norm_neg,← mem_box_norm]
  have ha := Construction.Displacement.add_mem h₀ hv
  rw [show y-z+v = y+(-z+v) by abel,Ward.Stream.word]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Ward.potential,Contact.flux,Contact.cut_zero (by omega : 0 < H+2)
    (Discrete.Cover.Interpolation.outside hp p.outer (p.center k) hy ha),zero_mul,mul_zero]

theorem physical_shift (F : Difference.Tensor) (b : Spacing) (z : Site) (i j : Fin 3) :
    physical b (moved z F) i j = fun y => physical b F i j (y-z) := rfl

theorem experiment_shift (s : Sizes a u h m) (p : Layout m H (horizon a u) x)
    (hh : 32*m ≤ H) (hr : 3*r ≤ m) (hl : u^3/4 < a.val*r)
    (hab : a.val ≤ (mesh N).val) (hba : (mesh N).val ≤ 2*a.val)
    (hb : (mesh N).val ≤ 1) (hw : 128*w ≤ (mesh N).val*m) (hw₀ : 0 ≤ w)
    (hz : z ∈ box m) :
    Experiment N m (horizon a u) w u x
      (extend (mesh N) (horizon a u) (moved z (soft r (word (mesh N) H x)))) := by
  refine Ward.Stream.experiment s p hh hw hw₀ hb (affine_shift p hh hr hz _) ?_
  intro i j
  constructor
  · let F := soft r (word (mesh N) H x)
    rw [physical_shift]
    exact regular_shift (f := physical (mesh N) F i j)
      (Discrete.Cover.Interpolation.word_regular s p hr hl hab hba i j).1 z
  intro y hy
  rw [physical,padded_shift p hh hr hz _ _ _ hy,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Translation
end
