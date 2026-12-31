module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross.Twin

/-! A single valid cut controls every centered determinant
coefficient. The tails on the two sides are paid by the same
fourth moments, even for signed insertions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross

open WordJet (Direction testNorm)
open WordJet.Shield
open PowerSeries Finset
open scoped Classical

variable {Ω B : Type} [Fintype Ω] [Fintype B]
    (q : Ω → ℝ) (b : Ω → B) (F : Ω → Direction) (m H : Ω → ℝ)

variable {q b F m H} {T δ K : ℝ} {k : ℕ} {σ : Ω → Ω → Ω}

omit [Fintype B] in
private theorem square {G : Ω → Ω → ℝ} (hg : ∀ x y, |G x y| ≤ 1)
    (hq : ∀ x, 0 ≤ q x) (hf : ∑ x, q x * testNorm k 1 (F x)^4 ≤ K) :
    total univ q b (fun x y => coeff k (C (G x y) * (F x * F y)) ^ 2) ≤ 2*K := by
  let N := fun x => testNorm k 1 (F x)^4
  refine (total_mono (fun x _ => hq x) (G := fun x y => N x + N y) ?_).trans ?_
  · intro x y
    simpa only [zero_mul,sub_zero,map_zero,zero_pow (by decide : 4 ≠ 0),add_zero,N] using
      test_square k (hg x y) (F x) (F y) 0 0
  rw [total_add,total,total,twin_left (fun x _ => hq x),twin_right (fun x _ => hq x),two_mul]
  exact add_le_add hf hf

omit [Fintype B] in
theorem pay (hq : ∀ x, 0 ≤ q x) (hm : ∀ x, |m x| ≤ 1) (hh : ∀ x, |H x| ≤ 1)
    (hc : Cut univ b m H σ F) (hs : mix univ q b σ δ)
    (ht : 0 < T) (hf : ∑ x, q x * testNorm k 1 (F x)^4 ≤ K) :
    |coeff k (determinant q b F m H)| ≤ T*δ + 2*(2*K)/T := by
  rw [determinant,map_sub,joint_coeff,joint_coeff]
  have h₀ (x y) : |m x * H y| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hh y)).trans (hm x)
  refine truncate (fun x _ => hq x) ht hs ?_
    (square (G := fun x y => m x * H y) h₀ hq hf)
    (square (G := fun _ y => m y * H y) (fun _ y => h₀ y y) hq hf)
  intro x hx y hy he
  rw [crossedTest,straightTest,hc.inside x hx y hy he,hc.outside y hy x hx he.symm,
    hc.product x hx y hy he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross
end
