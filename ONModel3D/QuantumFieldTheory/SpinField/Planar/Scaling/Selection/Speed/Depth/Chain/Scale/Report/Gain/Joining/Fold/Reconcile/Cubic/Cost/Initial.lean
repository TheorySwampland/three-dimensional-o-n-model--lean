module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Adjacent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A close probe uses the original realization and its same finite Gram
witness. The larger per-leg bound absorbs the change of the zero coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic.Cost

open Network Contact WordJet PowerSeries
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready)
open scoped Classical

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ} {b : Book κ}
    {t : F.Tone} {r : Realization b t} {f g : Words t → Direction}
    {K δ η M ε : ℝ} {j k : ℕ}

def Near (t : F.Tone) (ε : ℝ) (j k : ℕ) (f g : Words t → Direction) (η : ℝ) : Prop :=
  ∀ w, Ready ε t j w → testNorm k 1 (f w - g w) ≤ η

theorem double (hK : 1 ≤ K) : 1 ≤ 2*K :=
  one_le_mul_of_one_le_of_one_le (by norm_num) hK

private theorem increase (hK : 1 ≤ K) (n : ℕ) :
    1 + K^(n+1) ≤ (2*K)^(n+1) := by
  rw [mul_pow]
  exact (add_le_add (one_le_pow₀ hK) le_rfl).trans
    ((two_mul _).symm.trans_le (mul_le_mul_of_nonneg_right
      (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.succ_ne_zero n))
      (pow_nonneg (zero_le_one.trans hK) _)))

variable (hK : 1 ≤ K) (hd : 0 ≤ δ) (hη : 0 ≤ η) (he : η ≤ 1)
    (hi : Initial b t ε j r f K δ) (hm : 1 ≤ M)
    (hf : Controlled t ε j k f K M) (hn : Near t ε j k f g η)

include hK hd hη hi
theorem original : Initial b t ε j r f (2*K) (δ+η) := by
  have h := hi.mono hK (by linarith only [hK] : K ≤ 2*K) hd
  exact ⟨h.source,h.target,fun w hw => (h.close w hw).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hη)
      (pow_nonneg (zero_le_one.trans (double hK)) _))⟩

include he hn in
theorem changed : Initial b t ε j r g (2*K) (δ+η) := by
  have h := original hK hd hη hi
  have hx (w : Words t) (hw : Ready ε t j w) : |coeff 0 (g w) - coeff 0 (f w)| ≤ η := by
    rw [abs_sub_comm,← map_sub]
    exact (test_constant k 1 _).trans (hn w hw)
  refine ⟨?_,h.target,?_⟩
  · intro w hw
    have h₀ : |coeff 0 (g w)| - |coeff 0 (f w)| ≤ 1 :=
      (abs_sub_abs_le_abs_sub _ _).trans ((hx w hw).trans he)
    exact (sub_le_iff_le_add.mp h₀).trans ((add_le_add le_rfl (hi.source w hw)).trans
      (increase hK w.card))
  intro w hw
  refine (abs_sub_le _ (coeff 0 (f w)) _).trans ?_
  have hb := one_le_pow₀ (n := w.card+1) (double hK)
  have hh := mul_le_mul_of_nonneg_left hb hη
  rw [mul_one] at hh
  have hu := (hi.mono hK (by linarith only [hK] : K ≤ 2*K) hd).close w hw
  rw [add_mul,add_comm]
  exact add_le_add hu ((hx w hw).trans hh)

omit hd hη hi [Fintype κ] [DecidableEq κ] in
include hf hm he hn in
theorem controlled : Controlled t ε j k g (2*K) M := by
  intro w hw
  refine (sub_add_bound (testNorm k 1) (g w) (f w)).trans ?_
  rw [← neg_sub,map_neg_eq_map]
  refine (add_le_add ((hn w hw).trans (he.trans hm)) (hf w hw)).trans ?_
  have hv := mul_le_mul_of_nonneg_left (increase hK w.card) (zero_le_one.trans hm)
  rwa [mul_add,mul_one] at hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic.Cost
end
