module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Layer.Step
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Successive fine and coarse widths with common admissible radius.
For an intermediate stop, that radius is exactly the remaining
physical scale of the source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Reference Reference.Boundary Reference.Locality
open Filter Finset Real
open scoped Topology Classical

open Atlas
open QFTInfra.Foundation (Point)

namespace Tower

variable {n b m : ℕ} {W E Z : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k K M D C c κ μ a τ γ σ : ℝ}

structure Path (b m : ℕ) (c a τ : ℝ) where
  n : Fin (m+1) → ℕ
  positive : ∀ i, 0 < n i
  next : ∀ i : Fin m, n i.castSucc = n i.succ * b
  close : ∀ i, c / n i ≤ a
  far : ∀ i, τ*(2 / n i) ≤ log 2 * a

open Reference.Intermediate

namespace Path

variable (s : Resolution)

theorem consecutive (hm : m ≤ n) (i : Fin m) :
    s.width (n-i.val) = s.width (n-i.succ.val) * s.b := by
  rw [show n-i.val = (n-i.succ.val)+1 by simp only [Fin.val_succ]; omega]
  rw [Resolution.width,Resolution.width,pow_succ,mul_assoc]

def first (n : ℕ) (hc : c ≤ 4) (ht : τ ≤ log 2) :
    Path s.b (stop s.k n) c (s.radius n) τ where
  n i := s.width (n-i.val)
  positive _ := s.width_pos _
  next := consecutive s (by have := Reference.Intermediate.add s.k n; omega)
  close i := Schedule.location s (m := n) (Nat.le_of_lt_succ i.isLt) hc
  far i := Schedule.displacement s (m := n) (Nat.le_of_lt_succ i.isLt)
    (by linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 2)])

def full (n : ℕ) (hc : c ≤ 4) : Path s.b n c 4 0 where
  n i := s.width (n-i.val)
  positive _ := s.width_pos _
  next := consecutive s le_rfl
  close i := by
    have hp : 1 ≤ (s.width (n-i.val):ℝ) := by exact_mod_cast s.width_pos _
    exact (div_le_iff₀ (zero_lt_one.trans_le hp)).mpr (by linarith)
  far _ := by
    rw [zero_mul]
    exact mul_nonneg (log_nonneg (by norm_num)) (by norm_num)

theorem number {m n : ℕ} (e : m = n*b)
    (h : ∀ x : Space, ((patch (n*b) x (2/n)).card:ℝ) ≤ M*b^3)
    (y : Cell n) : ((Guide.nearby e y).card:ℝ) ≤ M*b^3 := by
  subst m
  exact h y.center

theorem near {m n : ℕ} (e : m = n*b) (ha : 0 < a) (ht : 0 ≤ τ)
    (he : τ*(2/n) ≤ log 2 * a) (z : Space)
    (y : Cell n) (x : Cell m) (h : x ∈ Guide.nearby e y) :
    rate n τ a z y - rate m τ a z x ≤ log 2 := by
  subst m
  exact displacement z ha ht he h

end Path

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
