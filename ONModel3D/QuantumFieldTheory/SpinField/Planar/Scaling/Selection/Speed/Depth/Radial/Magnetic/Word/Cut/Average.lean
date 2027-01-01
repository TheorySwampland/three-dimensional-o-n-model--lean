module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Series

/-! A signed template has a degree-independent total variation.
The power of the per-leg base needed to read it is bounded by
the fixed number of template points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut

open Finset WordJet PowerSeries
open Meet.Graph (Entries)
open scoped Classical

variable {α β κ : Type} [Fintype κ] {P : Program α β} {W : Wall α β κ}
    {L : ℕ} {H K M : ℝ} {R : Type*} [CommRing R] {N : RingSeminorm R}
    {e : ℝ →+* R} {f g : Multiset α → R}

namespace Program
theorem Budget.mean_bound (h : P.Budget L H) (hK : 1 ≤ K) (hM : 0 ≤ M)
    (he : ∀ x, N (e x) = |x|) (hf : ∀ i, N (f (P.free i)) ≤ M * K^((P.free i).card+1)) :
    N (P.mean e f) ≤ H * (M * K^(L+1)) := by
  have hk := zero_le_one.trans hK
  refine (map_sum_le_sum ..).trans (le_trans (b := P.variation * (M * K^(L+1))) ?_
    (mul_le_mul_of_nonneg_right h.signed (by positivity)))
  rw [variation,sum_mul]
  refine sum_le_sum fun i _ => (map_mul_le_mul ..).trans ?_
  rw [he]
  exact mul_le_mul_of_nonneg_left ((hf i).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hK (Nat.succ_le_succ ((Nat.le_add_right ..).trans (h.count i)))) hM))
      (abs_nonneg _)

theorem mean_sub (P : Program α β) (e : ℝ →+* R) (f g : Multiset α → R) :
    P.mean e f - P.mean e g = P.mean e (fun w => f w - g w) := by
  simp only [mean,mul_sub,sum_sub_distrib]

theorem mean_zero (P : Program α β) (f : Multiset α → Direction) :
    coeff 0 (P.mean C f) = P.mean (RingHom.id ℝ) (fun w => coeff 0 (f w)) := by
  simp only [mean,map_sum,coeff_C_mul,RingHom.id_apply]

end Program

namespace Wall

def cost (L : ℕ) (H K : ℝ) := H^2 * K^(L+L+1)

theorem cost_nonneg (L : ℕ) (H : ℝ) (hK : 1 ≤ K) : 0 ≤ cost L H K :=
  mul_nonneg (sq_nonneg _) (pow_nonneg (zero_le_one.trans hK) _)

def Checks (W : Wall α β κ) (p : Multiset α → Prop) :=
  ∀ k l i, p (((W.outside k).mul (W.inside l)).free i)

omit [Fintype κ]

theorem Bounded.matrix (h : W.Bounded L H) (hK : 1 ≤ K) (hM : 0 ≤ M)
    (he : ∀ x, N (e x) = |x|) (hf : W.Checks (fun w => N (f w) ≤ M*K^(w.card+1))) :
    Entries N (W.matrix e f) (M * cost L H K) := by
  intro i j
  refine (((h.outside i).mul (h.inside j)).mean_bound hK hM he (hf i j)).trans_eq ?_
  unfold cost
  ring

theorem matrix_sub (W : Wall α β κ) (e : ℝ →+* R) (f g : Multiset α → R) :
    W.matrix e f - W.matrix e g = W.matrix e (fun w => f w - g w) := by
  ext i j
  exact Program.mean_sub ..

theorem matrix_zero (W : Wall α β κ) (f : Multiset α → Direction) :
    (W.matrix C f).map (coeff 0) = W.matrix (RingHom.id ℝ) (fun w => coeff 0 (f w)) := by
  ext i j
  exact Program.mean_zero ..

end Wall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut
end
