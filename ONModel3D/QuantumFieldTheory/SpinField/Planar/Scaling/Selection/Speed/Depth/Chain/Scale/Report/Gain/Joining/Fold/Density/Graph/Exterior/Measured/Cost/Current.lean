module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Cost.Window
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Bound the measured column at the same time as the local inverse. A fixed finite dimension and the entire upper cutoff fit in an arbitrarily small additional exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Cost

open Finset Filter Network Network.Flow WordJet
open Flow.Mark (Space Book)
open Flow.Mark.Book (sphere)
open Real (exp log)
open scoped Classical Matrix Topology

variable {κ : Type} [Fintype κ] {F : Frame κ} {k n T : ℕ} {A B Z R δ ε : ℝ}
    {b : Book κ} {g : Sphere}
    {L : Space Direction →ₗ[Direction] Direction} {G : Sphere → Matrix κ κ Direction}
    {U : Sphere → Space Direction →ₗ[Direction] Direction}


open Meet (window PositiveScale depth)
open QFTInfra.Foundation (Point)

theorem current_bound (hδ : 0 < δ) (h : Bounded F b G U g T k δ A B) (i : κ) :
    testNorm k 1 (current F b G U g T i) ≤ T*(Fintype.card κ*exp (A+B)) := by
  rw [current_sum,Finset.sum_apply]
  refine Measured.count (by positivity) (card_range T).le fun n hn => ?_
  refine Measured.count (Real.exp_pos _).le (card_univ (α := κ)).le fun u _ => ?_
  have he := (h.1 n (mem_range.mp hn) u).trans
    (Real.exp_le_exp.mpr (sub_le_self _ (mul_nonneg hδ.le (Nat.cast_nonneg n))))
  rw [Real.exp_add]
  exact (map_mul_le_mul ..).trans (mul_le_mul he (h.2 u i) (apply_nonneg ..) (Real.exp_pos _).le)

omit [Fintype κ] in
theorem time (F : Frame κ) (z : Point 2) (a : ℤ) (j : ℕ) :
    sphere F.ratio (z,F.tone a) j = (z,F.tone (a+((F.long*j:ℕ):ℤ))) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change F.period^a*(F.period^F.long)^j = F.period^(a+((F.long*j:ℕ):ℤ))
  rw [zpow_add₀ F.period_pos.ne',zpow_natCast,pow_mul]

theorem shifted (F : Frame κ) (z : Point 2) (a : ℤ) (j : ℕ)
    (b : Book κ) (G : Sphere → Matrix κ κ Direction)
    (U : Sphere → Space Direction →ₗ[Direction] Direction) (T : ℕ) :
    clock F b G U (z,F.tone a) T ((F.long*j:ℕ):ℤ) =
      current F b G U (z,F.tone (a+((F.long*j:ℕ):ℤ))) T := by
  rw [stamp,time]

variable {l : Filter ℕ} {w : ℕ → ℝ}

theorem small (κ : Type) [Fintype κ] (hw : PositiveScale l w)
    (hε : 0 < ε) (D : ℕ) :
    ∀ᶠ s in l,
      (depth w D s:ℝ) * (Fintype.card κ*exp (ε/4*window w s+ε/4*window w s)) ≤
        exp (ε*window w s) := by
  filter_upwards [short hw (half_pos hε) (Fintype.card κ) (Nat.cast_nonneg _) D]
    with s hs
  rw [← mul_assoc,mul_comm _ (Fintype.card κ:ℝ)]
  refine (mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Cost
end
