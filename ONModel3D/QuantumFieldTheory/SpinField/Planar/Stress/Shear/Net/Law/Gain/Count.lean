module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Gain.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Gain.Cut

/-! Counting the surviving short terms and the rejected long terms
costs at most a twelfth power of the larger cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior

namespace Gain

def firstPrice (k : ℕ) (C : ℝ) := 4 * (Grid.Net.capacity k)^3 * 6^3 * C

variable {k : ℕ} {M L C E : ℝ}

theorem firstPrice_nonneg (k : ℕ) (hc : 0 ≤ C) : 0 ≤ firstPrice k C := by
  have := Grid.Net.capacity_pos k
  unfold firstPrice
  positivity

private theorem count_le (hk : 1 ≤ (k:ℝ)) (hL : 1 ≤ L) (hC : 0 ≤ C)
    (hE : 0 ≤ E) (a : Spacing) (j n : ℕ) (hn : n ≤ 3) :
    count (Grid.Net.Index k L) n (C*(a.val*L)^j*L^3) E ≤
      Grid.Net.capacity k ^ 3 * 6^3 * C * (a.val*L)^j * L^12 * E := by
  have h₁ : (Fintype.card (Fin n → Grid.Net.Index k L) : ℝ) ≤
      (Grid.Net.capacity k * L^3)^3 := by
    rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (Grid.card_le_dimension _) n).trans
      ((pow_le_pow_right₀ (Grid.one_le_dimension _) hn).trans
        (pow_le_pow_left₀ (Grid.dimension_pos _).le (Grid.Net.channels hk hL) _))
  have h₂ : (Fintype.card (Fin n → Axis) : ℝ) ≤ 6^3 := by
    rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
    have he : (Fintype.card Axis : ℝ) = 6 := by norm_num [Axis]
    rw [he]
    exact pow_le_pow_right₀ (by norm_num) hn
  have ha : 0 < a.val := a.property
  have hd := Grid.Net.capacity_pos k
  refine (mul_le_mul h₁ (mul_le_mul_of_nonneg_right h₂
    (by positivity : 0 ≤ C*(a.val*L)^j*L^3*E)) (by positivity) (by positivity)).trans_eq ?_
  ring

theorem price_le (hk : 1 ≤ (k:ℝ)) (hL : 1 ≤ L) (hlm : L ≤ M) (hC : 0 ≤ C)
    (hE : 0 ≤ E) (a : Spacing) (j : ℕ) :
    price (Grid.Net.Index k M) (Grid.Net.Index k L) M L
      (C*(a.val*M)^j) (C*(a.val*L)^j) E E ≤
      firstPrice k C * (a.val*M)^j * M^12 * E := by
  have ha : 0 < a.val := a.property
  have hd := Grid.Net.capacity_pos k
  have hM := hL.trans hlm
  have he : Grid.Net.capacity k ^ 3 * 6^3 * C * (a.val*L)^j * L^12 * E ≤
      Grid.Net.capacity k ^ 3 * 6^3 * C * (a.val*M)^j * M^12 * E := by gcongr
  have hu := count_le hk (hL.trans hlm) hC hE a j
  have hv := count_le hk hL hC hE a j
  refine (add_le_add (add_le_add (hu 2 (by decide)) ((hv 2 (by decide)).trans he))
    (add_le_add (hu 3 le_rfl) ((hv 3 le_rfl).trans he))).trans_eq ?_
  unfold firstPrice
  ring

end Gain

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
