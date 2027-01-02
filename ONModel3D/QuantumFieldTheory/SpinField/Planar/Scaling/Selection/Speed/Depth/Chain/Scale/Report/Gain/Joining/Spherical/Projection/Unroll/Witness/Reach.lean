module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Witness.Silent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Top.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A row at shell j is outside the original singleton and all earlier cuts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Unroll.Witness

open Network Network.Flow
open Registration
open Registration.Arm (Anchor)
open Critical (Spacing)
open Mixed (Graph)
open Pressure.Convolution (Carried)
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

variable (x : Cell (n*b))

local notation "z₀" => Anchor.cell x

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {i j : ℕ} (r : Fin F.ends.count)

def outer (j : ℕ) : Graph := Patch.image z₀ (pitch h (j+1)) t (F.ends.outer r)

theorem beyond (hj : j ≤ m) {a : ℝ} (ha : a ≤ (pitch h (j+1)).val/4)
    (k : Fin (outer h x r j).word.1) :
    a + M.guard*(outer h x r j).finalScale B k < dist ((outer h x r j).point k) x.center := by
  change Fin (F.ends.outer r).size at k
  have hh : (pitch h (j+1)).val/2 < dist ((outer h x r j).point k) x.center :=
    Patch.away z₀ (short h (Nat.succ_le_succ hj)) (h.ready.fit.high r k).2.le
      (h.ready.fit.high r k).1
  have hs : M.guard*(outer h x r j).finalScale B k ≤ (pitch h (j+1)).val/12 :=
    Patch.size z₀ h.ready.tiny B _ _ k
  refine lt_of_le_of_lt (add_le_add ha hs) (lt_of_le_of_lt ?_ hh)
  have hp : 0 < (pitch h (j+1)).val := (pitch h (j+1)).property
  linarith only [hp]

theorem packed (hj : j ≤ m) : Patch.Cut.Packed M (outer h x r j) :=
  MarkStep.Top.packed h.ready (short h (Nat.succ_le_succ hj)) z₀ r

theorem initial (hj : j ≤ m) (k : Fin (outer h x r j).word.1) :
    M.radius*ε + M.guard*(outer h x r j).finalScale B k <
      dist ((outer h x r j).point k) x.center := by
  refine beyond h x r hj ?_ k
  have he := pitch_mono h (Nat.zero_le (j+1))
  change K*(B^0*ε) ≤ (pitch h (j+1)).val at he
  rw [pow_zero,one_mul] at he
  have hu : 4*M.radius*ε ≤ (pitch h (j+1)).val :=
    (congrArg (· * ε) h.size).symm.le.trans he
  linarith only [hu]

theorem previous (ha : 64*M.guard ≤ B) (hj : j ≤ m) (hi : i < j)
    (k : Fin (outer h x r j).word.1) :
    8*M.guard*(pitch h (i+1)).val + M.guard*(outer h x r j).finalScale B k <
      dist ((outer h x r j).point k) x.center := by
  refine beyond h x r hj ?_ k
  have hp : 0 < M.guard := zero_lt_one.trans_le M.guard_pos
  have he := mul_le_mul_of_nonneg_right ha (pitch h j).property.le
  have hv := mul_le_mul_of_nonneg_left (pitch_mono h (show i+1 ≤ j from hi)) hp.le
  rw [old h j]
  linarith only [hv,he,mul_pos hp (pitch h j).property]

theorem cut (hj : j ≤ m) (hg : M.Valid Cell.center ε {x} g) {O : Graph}
    (hO : Patch.Cut.Packed M O)
    (hd : ∀ k, 8*M.guard*(pitch h (j+1)).val + M.guard*O.finalScale B k <
      dist (O.point k) x.center) :
    Patch.Cut.Setup M K t (pitch h 1) (pitch h (j+1)) j x.center g O := by
  have he := Nat.succ_le_succ hj
  refine ⟨h.ready,h.size,h.geometry,?_,short h he,tuned h _,guard h he,?_,hO,hd⟩
  · rw [show j+1 = 1+j by omega,progress]
  rw [show (1:ℕ) = 0+1 from rfl,step_size]
  exact (initial_inside h hg).1

theorem setup (ha : 64*M.guard ≤ B) (hj : j ≤ m) (hi : i < j)
    (hg : M.Valid Cell.center ε {x} g) :
    Patch.Cut.Setup M K t (pitch h 1) (pitch h (i+1)) i x.center g (outer h x r j) :=
  cut h x (hi.le.trans hj) hg (packed h x r hj) (previous h x r ha hj hi)

end Unroll.Witness

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
