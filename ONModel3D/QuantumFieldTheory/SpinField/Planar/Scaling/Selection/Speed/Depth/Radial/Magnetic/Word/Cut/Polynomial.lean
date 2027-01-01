module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Stable

/-! A fixed-order polynomial loss pays for all formal inverses
and for the difference of two consecutive inverses. The base at
degree zero remains uniform in the jet order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut

open Finset WordJet PowerSeries
open Meet.Graph (Entries inverse_difference)
open scoped Classical

variable {α β κ : Type} [Fintype κ] {P : Program α β} {W : Wall α β κ}
    {L : ℕ} {H K M : ℝ} {R : Type*} [CommRing R] {N : RingSeminorm R}
    {e : ℝ →+* R} {f g : Multiset α → Direction}

variable [DecidableEq κ] {u : Multiset α → ℝ} {U : Matrix κ κ ℝ}
    {δ : ℝ} {k : ℕ}
local notation "n" => (Fintype.card κ : ℝ)
namespace Wall

theorem Stable.bound (h : W.Stable f) (hw : W.Bounded L H)
    (hK : 1 ≤ K) (hM : 1 ≤ M)
    (hf : W.Checks (fun w => testNorm k 1 (f w) ≤ M * K^(w.card+1))) :
    Entries (testNorm k 1) (Arm.inverse (W.matrix C f)) ((M * feeAt κ L H K)^k * 8) := by
  let a := M * feeAt κ L H K
  have ha : 1 ≤ a := one_le_mul_of_one_le_of_one_le hM (fee_ge_one L H hK)
  have hp := zero_lt_one.trans_le ha
  have h₁ := hw.matrix (N := testNorm k 1) (e := C) hK (zero_le_one.trans hM)
    (fun x => by simp [testNorm]) hf
  have hs : n^2 * 4 * (a⁻¹ * (M * cost L H K)) ≤ 1/2 := by
    rw [mul_left_comm,inv_mul_le_iff₀ hp]
    unfold a feeAt
    linarith only [hM]
  have he := Arm.inverse_bound h.2.1 h.2.2 h₁ (inv_pos.mpr hp) (inv_le_one_of_one_le₀ ha) hs
  rw [inv_inv,show (2:ℝ)*4 = 8 by norm_num] at he
  exact he

theorem Stable.change (h : W.Stable f) (h' : W.Stable g) (hw : W.Bounded L H)
    (hK : 1 ≤ K) (hM : 1 ≤ M) (hd : 0 ≤ δ)
    (hf : W.Checks (fun w => testNorm k 1 (f w) ≤ M * K^(w.card+1)))
    (hg : W.Checks (fun w => testNorm k 1 (g w) ≤ M * K^(w.card+1)))
    (he : W.Checks (fun w => testNorm k 1 (f w-g w) ≤ δ * K^(w.card+1))) :
    let a := (M * feeAt κ L H K)^k * 8
    Entries (testNorm k 1) (Arm.inverse (W.matrix C f)-Arm.inverse (W.matrix C g))
      (n^2 * a^2 * (δ * cost L H K)) := by
  intro a
  have hx : Entries (testNorm k 1) (W.matrix C g - W.matrix C f) (δ * cost L H K) := by
    rw [matrix_sub]
    refine hw.matrix hK hd (fun x => by simp [testNorm]) ?_
    intro i j z
    rw [← neg_sub,map_neg_eq_map]
    exact he i j z
  have hh := inverse_difference h'.1 (mul_eq_one_comm.mp h.1)
    (h.bound hw hK hM hf) (h'.bound hw hK hM hg) hx
  exact fun i j => (hh i j).trans_eq (by dsimp only [a]; ring)

end Wall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut
end
