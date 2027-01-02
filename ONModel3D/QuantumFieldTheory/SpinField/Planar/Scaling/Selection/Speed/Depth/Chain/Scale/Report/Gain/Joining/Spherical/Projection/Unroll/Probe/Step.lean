module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Probe.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Raw.View
import Mathlib.Tactic.Linarith

/-! The fixed chart stays clear throughout the growth of the graph.
Only the physical rear row uses the canonical pole of the cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Unroll.Probe

open Network Network.Flow
open Registration
open Registration.Arm (Anchor)
open Critical (Spacing)
open Mixed (Graph)
open Mixed.Terminal (Same)
open Atlas (Cell Space)
open Letter.Period.Magnetic (N)
open Finset
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {K τ : ℝ}
    {t : Spacing} {n b m : ℕ} {v : Space} {g : Graph}
    (h : Patch.Link M K τ t n b m)

local notation "B" => F.ratio.val
local notation "ε" => (1/((n*b:ℕ):ℝ))
local notation "σ" => (1/(n:ℝ))

variable [Fintype κ] {o : F.Tables} {l : Grade.Gain F o} {book : Mark.Book κ}
    {η : Wide} {C A Δ H : ℝ} (p : Grade.Raw l book η C A Δ)
    (x : Cell (n*b)) (q : Patch.Station M Cell.center x H)
    (w : Space) (Z : Mark.Space ℝ →ₗ[ℝ] ℝ)

local notation "z₀" => Anchor.cell x

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable (z : Anchor v)

def value (i j : ℕ) (g : Graph) :=
  Z ((current h z i j g).state w book p.L p.D F)

def front (i j : ℕ) : (κ → ℝ) →ₗ[ℝ] ℝ where
  toFun y := ∑ k, y k * ∑ r, (F.ends.right k r * Patch.factor F t p.δ r) *
    value h p w Z z (i+1) j (seed h z i r)
  map_add' x y := by simp only [Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' c y := by simp only [Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc,RingHom.id_apply]

variable {w Z} (a : Admissible M p n v w Z)
include a

theorem available {i j : ℕ} (hg : Inside h v i g) (hj : i+j < m) :
    Patch.Cut.Available M v w z (pitch h (i+1)) (pitch h (i+j+1)) j g
      Registration.vacuum := by
  refine ⟨a.unit,fun i => Fin.elim0 i,?_,?_⟩
  · have hr : Patch.Cut.Reaches M v (current h z i (j+1) g) (M.radius*(σ/2)) :=
      fun k => Arm.old (tight_before h z hg (show i+(j+1) ≤ m by omega)) k
    exact hr.openAt a.room
  have h₁ := pitch_mono h (show i+j+1 ≤ m by omega)
  have h₂ := last_cut h a.guard
  exact (mul_le_mul (show (5:ℝ) ≤ 8*M.guard by linarith only [M.guard_pos]) h₁
    (pitch h _).property.le (by linarith only [M.guard_pos])).trans (h₂.trans a.room)

theorem reset (he : F.ends = book.ends)
    {i j : ℕ} (hg : Inside h v i g) (hj : i+j < m) :
    value h p w Z z i j g = value h p w Z z i (j+1) g +
      front h p w Z z (i+j) 0 (p.D (Unroll.Raw.row h p z i j g)) :=
  Patch.Cut.Raw.test_step p Z a.test (setup h (empty h) hg hj)
    (available h p z a hg hj) he

end Unroll.Probe

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
