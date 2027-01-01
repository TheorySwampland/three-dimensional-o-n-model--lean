module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit.Label
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reversal acts diagonally before and after the average over the low band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity

open Network Network.Flow Critical
open Eliminate (Label low averaged bandTurn)
open Mark (negative)
open scoped Classical RealInnerProductSpace

variable {κ : Type} [Fintype κ] {Q : FieldLaw 2} {Δ p₀ : ℝ}
    (s : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ p₀))

open Eliminate (turnList turned turnList_single turnList_averaged)
open Letter.Packet.Field.Annulus.Symmetry (factor)
open Recovery.Letter.Restart.Symmetry (Signed)

variable {a b : ℝ}

theorem factor_negative {n : ℕ} (f : Fin n → Fin 2) : factor negative f = (-1:ℝ)^n := by
  simp [factor,negative,Signed.sign]

private def read (w : Label a b) : (Label a b →₀ ℝ) →ₗ[ℝ] ℝ where
  toFun x := x w
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem reverse_list (w : Label a b) (x : Label a b →₀ ℝ) :
    read w (turnList (1,negative) x) = (-1:ℝ)^w.val.length * x w := by
  have he : (read w).comp (turnList (1,negative)) = ((-1:ℝ)^w.val.length) • read w := by
    refine Finsupp.lhom_ext' fun v => LinearMap.ext_ring ?_
    change read w (turnList (1,negative) (Finsupp.single v 1)) =
      (-1:ℝ)^w.val.length • read w (Finsupp.single v 1)
    rw [turnList_single,Mark.Orbit.turned_paint,show Mark.Orbit.paint negative v = v from rfl,
      map_smul,factor_negative]
    by_cases h : v = w
    · rw [h]
    rw [show read w (Finsupp.single v 1) = 0 from Finsupp.single_eq_of_ne' h,
      smul_zero,smul_zero]
  exact DFunLike.congr_fun he x

theorem list (c : κ → Label a b →₀ ℝ) (j : κ) (w : Label a b) :
    let f := averaged s.system s.orthogonal e c
    (-1:ℝ)^w.val.length * f j w = ∑ i, entry s e i j * f i w := by
  dsimp only
  rw [← reverse_list,turnList_averaged,map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul (read w) _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity
end
