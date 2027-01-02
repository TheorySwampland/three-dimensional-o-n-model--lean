module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Front
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Raw.View
import Mathlib.Tactic.Ring

/-! Propagate the marked row at every intervening width using the same dual. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Raw

open Filter Finset Real
open scoped Topology Classical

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

open Network.Flow.Mark (Book)
variable [Fintype κ] {o : F.Tables} {l : Grade.Gain F o} {book : Book κ}
    {η : Wide} {C A Δ : ℝ}
    (p : Grade.Raw l book η C A Δ) (z : Anchor v) (O : Graph)

def response (i j : ℕ) (y : κ → ℝ) : κ → ℝ :=
  ∑ k, y k • ∑ r, (F.ends.right k r * Patch.factor F t p.δ r) •
    row h p z (i+1) j (seed h z i r)

variable {O}

private theorem linear_step {ι : Type} [Fintype ι] (a b : ι → ℝ)
    (c : ι → κ → ℝ) (P : κ → ι → ℝ) (L : (κ → ℝ) →ₗ[ℝ] ℝ)
    (hv : ∀ r, a r = b r + L (c r)) (y : κ → ℝ) :
    (∑ k, y k * ∑ r, P k r * a r) = (∑ k, y k * ∑ r, P k r * b r) +
      L (∑ k, y k • ∑ r, P k r • c r) := by
  simp only [hv,map_sum,map_smul,smul_eq_mul,mul_add,sum_add_distrib]

theorem increment (he : F.ends = book.ends) (ho : Outside h v O)
    {i j : ℕ} (hj : i+1+j < m) (y : κ → ℝ) :
    front h p z O i j y = front h p z O i (j+1) y +
      front h p z O (i+1+j) 0 (p.D (response h p z i j y)) := by
  exact linear_step
    (fun r => value h p z O (i+1) j (seed h z i r))
    (fun r => value h p z O (i+1) (j+1) (seed h z i r))
    (fun r => row h p z (i+1) j (seed h z i r))
    (fun k r => F.ends.right k r * Patch.factor F t p.δ r)
    ((front h p z O (i+1+j) 0).comp p.D)
    (fun r => reset h p z he ho (g := seed h z i r)
      (template_inside h z (i := i) (by omega) r) hj) y

theorem front_step (he : F.ends = book.ends) (ho : Outside h v O)
    (k : ℕ) (hk : k < m) (i : ℕ) (hi : i < k) (y : κ → ℝ) :
    front h p z O i (k-1-i) y = front h p z O i (k-i) y +
      front h p z O k 0 (p.D (response h p z i (k-1-i) y)) := by
  have hh := increment h p z he ho (i := i) (j := k-1-i) (by omega) y
  rwa [show i+1+(k-1-i) = k by omega,show k-1-i+1 = k-i by omega] at hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Raw
end
