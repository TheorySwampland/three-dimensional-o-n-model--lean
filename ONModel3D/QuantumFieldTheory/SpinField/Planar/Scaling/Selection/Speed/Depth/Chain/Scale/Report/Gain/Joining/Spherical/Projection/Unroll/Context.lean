module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Earlier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A common remote test is far enough for each cut along
the arm and every shorter arm emitted by a template. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

namespace Unroll

open Network Network.Flow
open Critical (Spacing)
open Mixed (Graph)
open Registration
open Registration.Arm (Anchor)
open Atlas (Cell)
open Letter.Period.Magnetic (N)

variable {κ : Type} {F : Frame κ} {M : Model F} {K τ : ℝ}
    {t : Spacing} {n b m : ℕ} {v : Atlas.Space}
    (h : Patch.Link M K τ t n b m)

local notation "B" => F.ratio.val
local notation "δ" => (1/((n*b:ℕ):ℝ))
local notation "σ" => (1/(n:ℝ))

structure Outside (h : Patch.Link M K τ t n b m) (v : Atlas.Space) (O : Graph) : Prop where
  packed : Patch.Cut.Packed M O
  far : ∀ i, 8*M.guard*(pitch h m).val + M.guard*O.finalScale F.ratio.val i < dist (O.point i) v

def Inside (_h : Patch.Link M K τ t n b m) (v : Atlas.Space) (i : ℕ) (g : Graph) :=
  M.Valid (fun _ : Unit => v) (level F n b i) {()} g ∧ i ≤ m+1

variable {O g : Graph} {i j : ℕ}

theorem setup (ho : Outside h v O) (hg : Inside h v i g) (hj : i+j < m) :
    Patch.Cut.Setup M K t (pitch h (i+1)) (pitch h (i+j+1)) j v g O := by
  have he : i+j+1 ≤ m+1 := by omega
  refine ⟨h.ready,h.size,h.geometry,?_,short h he,tuned h _,guard h he,?_,ho.packed,?_⟩
  · rw [show i+j+1 = i+1+j by omega,progress]
  · rw [step_size]
    exact hg.1
  intro k
  have hp : 0 < M.guard := zero_lt_one.trans_le M.guard_pos
  exact lt_of_le_of_lt (add_le_add
    (mul_le_mul_of_nonneg_left (pitch_mono h (show i+j+1 ≤ m by omega)) (by positivity))
    le_rfl) (ho.far k)

theorem template_inside (z : Anchor v) (hi : i < m) (k : Fin F.ends.count) :
    Inside h v (i+1) (Patch.image z (pitch h (i+1)) t (F.ends.inner k)) := by
  have he := Nat.succ_le_succ hi.le
  exact ⟨h.ready.valid (unitAt h he) (u := fun _ : Unit => v) (x := ()) z k,he⟩

theorem initial_inside {I : Type} {u : I → Atlas.Space} {x : I}
    (hg : M.Valid u δ {x} g) : Inside h (u x) 0 g := by
  have he : level F n b 0 = δ := by rw [level,pow_zero,one_mul]
  refine ⟨?_,Nat.zero_le _⟩
  rw [he]
  refine ⟨hg.1,hg.2.1,hg.2.2.1,hg.2.2.2.1,fun i => ?_⟩
  obtain ⟨y,hy,hs⟩ := hg.2.2.2.2 i
  rw [mem_singleton.mp hy] at hs
  exact ⟨(),mem_singleton_self _,hs⟩

end Unroll

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
