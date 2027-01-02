module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Probe.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Raw.Physical

/-! Transport a full incoming row through the fixed functional.
The coefficient vector is the same ordinary response used for the scalar test. -/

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

variable {w Z} (z : Anchor v) (a : Admissible M p n v w Z)
include a in
theorem increment (he : F.ends = book.ends) {i j : ℕ} (hj : i+1+j < m) (y : κ → ℝ) :
    front h p w Z z i j y = front h p w Z z i (j+1) y +
      front h p w Z z (i+1+j) 0 (p.D (Unroll.Raw.response h p z i j y)) := by
  let Q := (front h p w Z z (i+1+j) 0).comp p.D
  let W := fun k r => F.ends.right k r * Patch.factor F t p.δ r
  have hh (r : Fin F.ends.count) :
      value h p w Z z (i+1) j (seed h z i r) =
        value h p w Z z (i+1) (j+1) (seed h z i r) +
          Q (Unroll.Raw.row h p z (i+1) j (seed h z i r)) :=
    reset h p z a he (template_inside h z (by omega : i < m) r) hj
  change (∑ k, y k * ∑ r, W k r * value h p w Z z (i+1) j (seed h z i r)) =
    (∑ k, y k * ∑ r, W k r * value h p w Z z (i+1) (j+1) (seed h z i r)) +
    Q (∑ k, y k • ∑ r, W k r • Unroll.Raw.row h p z (i+1) j (seed h z i r))
  simp only [hh,map_sum,map_smul,smul_eq_mul,mul_add,sum_add_distrib]

include a in
theorem front_step (he : F.ends = book.ends)
    (k : ℕ) (hk : k < m) (i : ℕ) (hi : i < k) (y : κ → ℝ) :
    front h p w Z z i (k-1-i) y = front h p w Z z i (k-i) y +
      front h p w Z z k 0 (p.D (Unroll.Raw.response h p z i (k-1-i) y)) := by
  have hh := increment h p z a he (i := i) (j := k-1-i) (by omega) y
  rwa [show i+1+(k-1-i) = k by omega,show k-1-i+1 = k-i by omega] at hh

theorem emitted_read {L T : Table.Map Graph} (r : Reads M p x w Z L T)
    {i j : ℕ} (he : i+1+j=m) (y : κ → ℝ) :
    N.eval _ (Unroll.Raw.written h p z₀ i j y) T = front h p w Z z₀ i j y := by
  let Q := ((N.eval Graph).flip T).toLinearMap
  have ht (k : Fin F.ends.count) :
      Q (M.raw σ (current h z₀ (i+1) j (seed h z₀ i k))) =
        value h p w Z z₀ (i+1) j (seed h z₀ i k) :=
    r.output _ (tight h z₀ (template_inside h z₀ (show i < m by omega) k) he)
  change Q (Unroll.Raw.written h p z₀ i j y) = _
  simp only [Unroll.Raw.written,map_sum,map_smul,ht,smul_eq_mul]
  rfl

end Unroll.Probe

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
