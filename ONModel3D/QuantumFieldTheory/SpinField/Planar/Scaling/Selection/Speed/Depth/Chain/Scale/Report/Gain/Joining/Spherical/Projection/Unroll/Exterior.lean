module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Narrow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Restriction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Registration

/-! A fixed exterior supplies separate tests at the two registration
prices. Only the cap around the actual child is required at the
terminal scale. -/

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

structure Reads (M : Model F) (p : Grade.Sample l book η C A Δ)
    (x : Cell (n*b)) (O : Graph) (L R : Table.Map Graph) : Prop where
  input : ∀ g, M.Valid Cell.center (1/((n*b:ℕ):ℝ)) {x} g →
    N.eval _ (M.raw (1/((n*b:ℕ):ℝ)) g) L = Mixed.Magnetic.globalAt p M (Patch.union g O)
  output : ∀ g, Tight M n x.center g →
    N.eval _ (M.raw (1/(n:ℝ)) g) R = Mixed.Magnetic.globalAt p M (Patch.union g O)

variable {O} {L R : Table.Map Graph}

theorem direct_read (a : Reads M p x O L R) (g : M.Label Cell.center ε {x}) :
    N.eval _ (h.climb x (M.raw ε g.val)) R = value h p z₀ O 0 m g.val := by
  rw [climb h x g]
  exact a.output _ (tight h z₀ (initial_inside h g.property) (Nat.zero_add m))

theorem emitted_read (a : Reads M p x O L R) {i j : ℕ} (he : i+1+j=m) (y : κ → ℝ) :
    N.eval _ (written h p z₀ i j y) R = front h p z₀ O i j y := by
  let T := ((N.eval Graph).flip R).toLinearMap
  exact written_read h p z₀ O (L := T) (fun k =>
    a.output _ (tight h z₀ (template_inside h z₀ (show i < m by omega) k) he)) y

theorem original_read (a : Reads M p x O L R) (g : M.Label Cell.center ε {x}) :
    N.eval _ (M.raw ε g.val) L = value h p z₀ O 0 0 g.val := a.input _ g.property

end Unroll

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
