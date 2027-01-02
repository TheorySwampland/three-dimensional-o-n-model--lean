module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Witness.Reach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Raw.Balance
import Mathlib.Tactic.Linarith

/-! Identify the terminal row at its own pole and telescope the earlier cuts. -/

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

variable [Fintype κ] {o : F.Tables} {l : Grade.Gain F o} {book : Mark.Book κ}
    {η : Wide} {C A Δ H : ℝ} (p : Grade.Raw l book η C A Δ)
    (x : Cell (n*b)) (q : Patch.Station M Cell.center x H)

local notation "z₀" => Anchor.cell x

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {j : ℕ} (r : Fin F.ends.count)
local notation "out" => outer h x r j

theorem endpoint (hj : j ≤ m) (hg : M.Valid Cell.center ε {x} g) :
    Raw.value h p z₀ out 0 j g = (Patch.union (current h z₀ 0 j g) out).value
      (z₀).pole book p.L p.D F := by
  have h₀ := cut h x hj hg (O := Registration.vacuum)
    ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    (fun i => Fin.elim0 i)
  have hd (i) := (h.ready.fit.high r i).2.le
  have hg' := h₀.packed z₀ (Nat.le_succ j)
  have hs := h₀.local_pattern z₀ (h.ready.fit.high r)
  have hu := hg'.union (packed h x r hj) hs
  have hv := (h₀.inner z₀ (le_refl j)).openAt
    (show (pitch h (j+1)).val/4 ≤ dist x.center (-(z₀).pole) by
      linarith only [(z₀).length,h₀.short])
  have hx := (h₀.range z₀ hd).openAt (h₀.limit.trans (z₀).length)
  exact Mixed.Magnetic.Raw.independence p h.ready.fit hu.safety M.spacing hu.internal (z₀).norm
    (Patch.Cut.combine hv hx) hu.small

def correction (O : Graph) (j : ℕ) (y : N Graph) :=
  ∑ i ∈ range j, Raw.front h p z₀ O i 0 (p.D (sampled h x q p.δ i y))

open Letter.Period.Magnetic.Initial (Tested)

theorem test (O : Graph) (hj : j ≤ m) : Tested (correction h p x q O j) :=
  tested_sum (range j)
    (fun i y => Raw.front h p z₀ O i 0 (p.D (sampled h x q p.δ i y))) fun i hi =>
      test_row h x q p.δ ((mem_range.mp hi).le.trans hj) ((Raw.front h p z₀ O i 0).comp p.D)

variable (he : F.ends = book.ends) (ha : 64*M.guard ≤ F.ratio.val)
    (hq : q.read = fun g => g.value (Anchor.cell x).pole book p.L p.D F)

include he ha hq in
theorem telescope (hj : j ≤ m) (g : M.Label Cell.center ε {x}) :
    Mixed.Magnetic.Raw.globalAt p M (Patch.union g.val out) -
        correction h p x q out j (M.raw ε g.val) =
      (Patch.union (current h z₀ 0 j g.val) out).value (z₀).pole book p.L p.D F := by
  have e (i : ℕ) (hi : i ≤ j) :
      Raw.value h p z₀ out 0 0 g.val = Raw.value h p z₀ out 0 i g.val +
        correction h p x q out i (M.raw ε g.val) := by
    induction i with
    | zero => rw [correction,range_zero,sum_empty,add_zero]
    | succ i ih =>
      have hs' : Patch.Cut.Setup M K t (pitch h 1) (pitch h (0+i+1)) i x.center g.val out := by
        rw [Nat.zero_add]
        exact setup h x r ha hj hi g.property
      have hr : Raw.value h p z₀ out 0 i g.val =
          Raw.value h p z₀ out 0 (i+1) g.val +
            Raw.front h p z₀ out i 0 (p.D (Raw.row h p z₀ 0 i g.val)) := by
        simpa only [Nat.zero_add] using (show Raw.value h p z₀ out 0 i g.val =
          Raw.value h p z₀ out 0 (i+1) g.val +
          Raw.front h p z₀ out (0+i) 0 (p.D (Raw.row h p z₀ 0 i g.val)) from
            Patch.Raw.mark_step p he z₀ hs')
      have ht : sampled h x q p.δ i (M.raw ε g.val) = Raw.row h p z₀ 0 i g.val :=
        Raw.scan h p x q hq g i ((Nat.le_succ i).trans (hi.trans hj))
      rw [ih (by omega),hr,correction,correction,sum_range_succ,ht]
      abel
  rw [← endpoint h p x r hj g.property,sub_eq_iff_eq_add]
  exact e j le_rfl

end Unroll.Witness

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
