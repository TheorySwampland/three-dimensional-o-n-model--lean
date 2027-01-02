module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Adjacent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine.Reference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Small errors on the original words preserve the same real chart at order zero. The extra factor in the per-leg bound also absorbs the full jet error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Perturb

open Network Real Filter Finset WordJet PowerSeries
open Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready Margin)
open Contact (Words Initial Valid Controlled Realization fill code)
open Cut.Program (gain gain_one)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ}
    {b : Book κ} {t : F.Tone} {r : Realization b t} {f g : Words t → Direction}
    {j k L : ℕ} {K A B H M δ c σ ε : ℝ}

private theorem double (hK : 1 ≤ K) (n : ℕ) :
    1 + K^(n+1) ≤ (2*K)^(n+1) := by
  rw [mul_pow]
  refine (add_le_add (one_le_pow₀ (n := n+1) hK) le_rfl).trans ?_
  rw [← two_mul]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (Nat.succ_ne_zero _))
    (pow_nonneg (zero_le_one.trans hK) _)

theorem initial (hi : Initial b t ε j r f K δ) (hK : 1 ≤ K) (hδ : 0 ≤ δ) (hd : δ ≤ 1)
    (hf : Controlled t ε j k f K M) (hM : 1 ≤ M)
    (hg : ∀ w, Ready ε t j w → testNorm k 1 (f w-g w) ≤ δ) :
    Initial b t ε j r g (2*K) δ ∧ Controlled t ε j k g (2*K) M := by
  have he (w) (hw : Ready ε t j w) : |coeff 0 (g w) - coeff 0 (f w)| ≤ δ := by
    rw [abs_sub_comm,← map_sub]
    exact (test_constant _ _ _).trans (hg w hw)
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro w hw
    have ha := he w hw
    rw [← sub_add_cancel (coeff 0 (g w)) (coeff 0 (f w))]
    exact (abs_add_le ..).trans
      ((add_le_add (ha.trans hd) (hi.source w hw)).trans (double hK _))
  · intro w hw
    exact (hi.target w hw).trans ((le_add_of_nonneg_left zero_le_one).trans (double hK _))
  · intro w hw
    refine (abs_sub_le _ (coeff 0 (f w)) _).trans
      ((add_le_add (he w hw) (hi.close w hw)).trans ?_)
    simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left (double hK w.card) hδ
  intro w hw
  have hy := hg w hw
  rw [← neg_sub,map_neg_eq_map] at hy
  rw [← sub_add_cancel (g w) (f w)]
  refine (map_add_le_add ..).trans ((add_le_add (hy.trans (hd.trans hM)) (hf w hw)).trans ?_)
  simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left
    (double hK w.card) (zero_le_one.trans hM)

theorem transport (hi : Initial b t ε j r f K (exp (-c*j))) (hK : 1 ≤ K)
    (hc : 4*σ ≤ c) (he : ∀ w, coeff 0 (g w) = coeff 0 (f w)) :
    Initial b t ε j r g K (exp (-(4*σ)*j)) := by
  refine ⟨fun w hw => (congrArg abs (he w)).trans_le (hi.source w hw),hi.target,?_⟩
  intro w hw
  rw [he]
  exact (hi.close w hw).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hc) (Nat.cast_nonneg _)))
    (pow_nonneg (zero_le_one.trans hK) _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Perturb
end
