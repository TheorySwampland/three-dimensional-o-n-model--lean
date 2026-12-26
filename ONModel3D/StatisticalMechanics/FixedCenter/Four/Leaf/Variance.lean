module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf.Density

/-! A local cancellation of second moments. The two signed currents on
a strand have equal squares on every conserved configuration. The
remaining two conditional second moments differ by the squares of the
couplings, exactly the terms in the radial Gaussian equation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf

open Finset
open Five.Angular (F Z)
open Moderate.Exchange (tableGain)

variable {V E : Type}

open Arrow (total net mean cov load avg)
open Strand (pair)

variable [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V} {J : E → ℝ} {a b : E}

theorem cov_symm (u v : E → V) (J t : E → ℝ) (f g : Five.Angular.Flow E → ℝ) :
    cov u v J t f g = cov u v J t g f := by
  unfold cov
  rw [mul_comm (avg _ _ _ _ f)]
  congr 1
  exact congrArg _ (funext fun m => mul_comm (f m) (g m))

theorem variance (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (a : E) :
    cov u v J t (fun m => total m a) (fun m => total m a) =
      avg u v J t (fun m => (net m a : ℝ)^2) + (J a)^2 - mean u v J t a ^ 2 := by
  rw [cov]
  simp only [← sq]
  rw [Net.square_eq u v hJ t, Arrow.avg_add (Arrow.moment_net_sq u v hJ t a)
    (Arrow.moment_const u v hJ t _), Arrow.avg_const u v hJ]
  rfl

theorem common_square (h : Strand.Link u v a b) (hoff : ∀ e, u e ≠ v e) (J t : E → ℝ) :
    avg u v J t (fun m => (net m a : ℝ)^2) = avg u v J t (fun m => (net m b : ℝ)^2) := by
  refine Arrow.avg_congr fun m hm => ?_
  have he := congrArg (fun n : ℕ => (n:ℝ)^2) (h.abs_net hoff hm)
  simpa only [Nat.cast_natAbs, Int.cast_abs, sq_abs] using he

theorem cancel_cov [DecidableEq E] (h : Strand.Link u v a b)
    (hoff : ∀ e, u e ≠ v e) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) :
    cov u v J t (fun m => total m b) (load (pair a b)) -
      cov u v J t (fun m => total m a) (load (pair a b)) =
    (J b)^2 - (J a)^2 - mean u v J t b ^ 2 + mean u v J t a ^ 2 := by
  have he : pair a b = pair b a := add_comm _ _
  rw [Strand.cov_load_pair u v hJ t a b, he, Strand.cov_load_pair u v hJ t b a,
    cov_symm u v J t (fun m => total m b) (fun m => total m a),
    variance u v hJ t a, variance u v hJ t b, common_square h hoff]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf
end
