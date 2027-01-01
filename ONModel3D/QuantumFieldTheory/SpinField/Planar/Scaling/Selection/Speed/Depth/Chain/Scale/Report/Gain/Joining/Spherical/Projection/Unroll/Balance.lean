module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Direct

/-! First telescope a single input without feedback. The full
unforced balance follows by applying the same bounded tests to a
registered normal measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Unroll

open Network Network.Flow
open Registration
open Registration.Arm (Anchor)
open Critical (Spacing)
open Mixed (Graph)
open Atlas (Cell Space)
open Letter.Period.Magnetic (N)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {K τ : ℝ}
    {t : Spacing} {n b m : ℕ} {v : Space} {g : Graph}
    (h : Patch.Link M K τ t n b m)

local notation "B" => F.ratio.val
local notation "ε" => (1/((n*b:ℕ):ℝ))
local notation "σ" => (1/(n:ℝ))

open Finset
open Letter.Period.Magnetic.Initial (Tested)
variable [Fintype κ] {o : F.Tables} {l : Grade.Gain F o} {book : Mark.Book κ}
    {η : Wide} {C A Δ H : ℝ} (p : Grade.Sample l book η C A Δ)
    (x : Cell (n*b)) (q : Patch.Station M Cell.center x H)
    (O : Graph)

local notation "z₀" => Anchor.cell x
local notation "V" => Mixed.Magnetic.globalAt p M

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {O} {L R : Table.Map Graph}
    (he : F.ends = book.ends)
    (hq : q.read = fun g => g.value (Anchor.cell x).pole book p.L p.D F)
    (ho : Outside h x.center O)
    (a : Reads M p x O L R)

include he hq ho a in
theorem direct_sum (g : M.Label Cell.center ε {x}) :
    N.eval _ (M.raw ε g.val) L = N.eval _ (h.climb x (M.raw ε g.val)) R +
      ∑ i ∈ range m, front h p z₀ O i 0 (p.D (sampled h x q p.δ i (M.raw ε g.val))) := by
  rw [original_read h p x a g,direct_read h p x a g]
  have e (j : ℕ) (hj : j ≤ m) :
      value h p z₀ O 0 0 g.val = value h p z₀ O 0 j g.val +
      ∑ i ∈ range j, front h p z₀ O i 0 (p.D (sampled h x q p.δ i (M.raw ε g.val))) := by
    induction j with
    | zero => rw [range_zero,sum_empty,add_zero]
    | succ j ih =>
      have hh := reset h p z₀ he ho (initial_inside h g.property) (j := j) (by omega)
      rw [Nat.zero_add] at hh
      have ht : sampled h x q p.δ j (M.raw ε g.val) = row h p z₀ 0 j g.val :=
        scan h p x q hq g j (by omega)
      rw [ih (by omega),hh,sum_range_succ,ht]
      abel
  exact e m le_rfl

include he hq ho a in
theorem balance {Y : N Graph} (hy : M.forget Cell.center ε {x}
    (M.restrict Cell.center ε {x} Y) = Y) :
    N.eval _ Y L = N.eval _ (h.climb x Y) R +
      ∑ i ∈ range m, front h p z₀ O i 0 (p.D (sampled h x q p.δ i Y)) := by
  have ht : Tested (fun Y => ∑ i ∈ range m,
      front h p z₀ O i 0 (p.D (sampled h x q p.δ i Y))) :=
    tested_sum (range m)
      (fun i Y => front h p z₀ O i 0 (p.D (sampled h x q p.δ i Y))) fun i hi =>
        test_row h x q p.δ (mem_range.mp hi).le ((front h p z₀ O i 0).comp p.D)
  exact on_support hy (f := fun Y => N.eval _ Y L) ⟨L,fun _ => rfl⟩
    ((Coupling.tested_climb h x R).add ht) (direct_sum h p x q he hq ho a)

end Unroll

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
