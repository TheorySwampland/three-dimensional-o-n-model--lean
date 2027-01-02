module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Guard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Raw.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Pick

/-! A fixed marked functional is used on the incoming graph and the
small outgoing cap. The two tests have different registration prices. -/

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

structure Reads (M : Model F) (p : Grade.Raw l book η C A Δ)
    (x : Cell (n*b)) (w : Space) (Z : Mark.Space ℝ →ₗ[ℝ] ℝ)
    (L T : Table.Map Graph) : Prop where
  input : ∀ g, M.Valid Cell.center (1/((n*b:ℕ):ℝ)) {x} g →
    N.eval _ (M.raw (1/((n*b:ℕ):ℝ)) g) L = Z (g.state w book p.L p.D F)
  output : ∀ g, Tight M n x.center g →
    N.eval _ (M.raw (1/(n:ℝ)) g) T = Z (g.state w book p.L p.D F)

structure Admissible (M : Model F) (p : Grade.Raw l book η C A Δ)
    (n : ℕ) (v w : Space) (Z : Mark.Space ℝ →ₗ[ℝ] ℝ) : Prop where
  guard : 64*M.guard ≤ F.ratio.val
  unit : ‖w‖ = 1
  room : M.radius*((1/(n:ℝ))/2) ≤ dist v (-w)
  test : ∀ x y, Same p.L x y → Z x = Z y

omit [Fintype κ] in
theorem empty : Outside h v Registration.vacuum :=
  ⟨⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,
    fun i => Fin.elim0 i⟩

omit [Fintype κ] in
theorem tight_before (z : Anchor v) {i j : ℕ} (hg : Inside h v i g) (hj : i+j ≤ m) :
    Tight M n v (current h z i j g) := by
  rcases hj.eq_or_lt with he|he
  · exact tight h z hg he
  have hv := current_valid h z hg he.le
  refine Model.recenter hv fun y _ => ⟨(),mem_singleton_self _,?_⟩
  rw [dist_self,zero_add]
  exact mul_le_mul_of_nonneg_left (half_level h (by omega)) M.radius_pos.le

end Unroll.Probe

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
