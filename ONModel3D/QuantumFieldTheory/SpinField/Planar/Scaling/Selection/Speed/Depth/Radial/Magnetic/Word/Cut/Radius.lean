module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Direction
import Mathlib.Tactic.NormNum

/-! Control a coefficient of the entire cut sum using a single inverse
radius. Only constant coefficients are charged at full price in each
factor. All positive coefficients share the same loss outside the graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut

open WordJet Finset
open scoped Classical
open PowerSeries

namespace Program

variable {α β : Type} {P : Program α β} {n k : ℕ} {M K V δ : ℝ}
    {f g : Slot α β → Direction}

theorem shrink {u : Direction} {B : ℝ} (hM : 1 ≤ M)
    (h₀ : |coeff 0 u| ≤ B) (h : testNorm k 1 u ≤ M * B) : testNorm k M⁻¹ u ≤ 2*B := by
  have hp := zero_lt_one.trans_le hM
  have hi := test_positive (inv_pos.mpr hp).le ((inv_le_one₀ hp).mpr hM) k u
  have hh := hi.trans (mul_le_mul_of_nonneg_left h (inv_pos.mpr hp).le)
  rw [inv_mul_cancel_left₀ hp.ne'] at hh
  refine (sub_add_bound (testNorm k M⁻¹) u (C (coeff 0 u))).trans ?_
  rw [testNorm,radius_C,realNorm_eq,two_mul]
  exact add_le_add hh h₀

theorem contract (u : Direction) (hM : 1 ≤ M) : testNorm k M⁻¹ u ≤ testNorm k 1 u := by
  have hp := zero_lt_one.trans_le hM
  simp only [testNorm,radius_eq,abs_one,one_pow,mul_one,abs_of_pos (inv_pos.mpr hp)]
  exact sum_le_sum fun _ _ => mul_le_of_le_one_right (apply_nonneg _ _)
    (pow_le_one₀ (inv_pos.mpr hp).le ((inv_le_one₀ hp).mpr hM))

theorem recover (u : Direction) (hM : 1 ≤ M) (k : ℕ) :
    |coeff k u| ≤ M^k * testNorm k M⁻¹ u := by
  have hp := zero_lt_one.trans_le hM
  have h := observe_bound k M⁻¹ u
  change |(M⁻¹)^k * coeff k u| ≤ _ at h
  rwa [abs_mul,abs_of_pos (pow_pos (inv_pos.mpr hp) _),inv_pow,inv_mul_le_iff₀ (pow_pos hp _)] at h

structure Sized (P : Program α β) (f : Slot α β → Direction) (k : ℕ) (K M : ℝ) : Prop where
  initial : ∀ i, ∀ t ∈ P.factors i, |coeff 0 (f t)| ≤ K ^ length t
  full : ∀ i, ∀ t ∈ P.factors i, testNorm k 1 (f t) ≤ M * K ^ length t

theorem Sized.small (h : P.Sized f k K M) (hK : 1 ≤ K) (hM : 1 ≤ M)
    (i : P.I) (t : Slot α β) (ht : t ∈ P.factors i) :
    testNorm k M⁻¹ (f t) ≤ (2*K)^length t := by
  have hn := zero_le_one.trans hK
  refine (shrink hM (h.initial i t ht) (h.full i t ht)).trans ?_
  rw [mul_pow]
  have hp : 1 ≤ length t := by cases t <;> simp [length]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (Nat.ne_of_gt hp)) (pow_nonneg hn _)

theorem coarse (h : P.Budget n V) (hK : 1 ≤ K) (hM : 1 ≤ M) (hf : P.Sized f k K M) :
    |coeff k (P.finish C f)| ≤ M^k * (V * (2*K)^(n+1)) := by
  refine (recover _ hM k).trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (zero_le_one.trans hM) _))
  exact finish_bound h (fun x => by simp [testNorm]) (one_le_mul_of_one_le_of_one_le
    (by norm_num) hK) (hf.small hK hM)

theorem successive (h : P.Budget n V) (hK : 1 ≤ K) (hM : 1 ≤ M) (hδ : 0 ≤ δ)
    (hf : P.Sized f k K M) (hg : P.Sized g k K M)
    (hd : ∀ i, ∀ t ∈ P.factors i, testNorm k 1 (f t - g t) ≤ δ * K^length t) :
    |coeff k (P.finish C f) - coeff k (P.finish C g)| ≤
      M^k * (V * (δ * (2*(2*K))^(n+1))) := by
  rw [← map_sub]
  refine (recover _ hM k).trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (zero_le_one.trans hM) _))
  refine finish_change h (fun x => by simp [testNorm])
    (one_le_mul_of_one_le_of_one_le (by norm_num) hK) hδ fun i t ht =>
    ⟨hf.small hK hM i t ht,hg.small hK hM i t ht,?_⟩
  exact ((contract _ hM).trans (hd i t ht)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans hK) (le_mul_of_one_le_left
      (zero_le_one.trans hK) (by norm_num)) _) hδ)

theorem initial (P : Program α β) (f : Slot α β → Direction) :
    coeff 0 (P.finish C f) = P.finish (RingHom.id ℝ) (fun t => coeff 0 (f t)) := by
  simp only [finish_eq_sum,coeff_zero_eq_constantCoeff_apply,map_sum,map_mul,map_prod,
    constantCoeff_C,RingHom.id_apply]

theorem recorded {u : Slot α β → ℝ} (h : P.Budget n V) (hK : 1 ≤ K) (hδ : 0 ≤ δ)
    (he : ∀ i, ∀ t ∈ P.factors i, |coeff 0 (f t)| ≤ K^length t ∧ |u t| ≤ K^length t ∧
      |coeff 0 (f t) - u t| ≤ δ * K^length t) :
    |coeff 0 (P.finish C f) - P.finish (RingHom.id ℝ) u| ≤ V * (δ * (2*K)^(n+1)) := by
  rw [initial]
  exact finish_change (N := realNorm) h (fun x => realNorm_eq x) hK hδ he

end Program

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut
end
