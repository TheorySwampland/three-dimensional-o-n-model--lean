module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Difference.Step
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A uniform progression estimate depends only on the price and the two approximation errors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Difference


open Set
open Blend (Affine Prepared Price)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped InnerProductSpace fwdDiff

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω x y z : H} {F : H → ℝ} {P r t B : ℝ}
    {Y Z : H →L[ℂ] H} {n k : ℕ}

variable {Y : ℕ → H →L[ℂ] H}

theorem Grid.value (h : Grid M Ω Y n r t) (a : Affine M Ω F)
    (hf : Price M Ω F P r) (hp : 0 ≤ P) (hk : k ∈ Icc (2*n) (4*n)) :
    |(fwdDiff (1:ℕ))^[k] (fun i => F (Y i Ω)) 0| ≤ 2^k*(4*P*(t*(2^k)^2)) := by
  have he : (fun i => F (Y i Ω)) = fun i => pair F Ω (Y i) (Y i) :=
    funext fun i => (diagonal a ⟨_,h.remote i,rfl⟩).symm
  have hM : ∀ i j, (fwdDiff (1:ℕ))^[i] Y j ∈ M.commutant :=
    fun i j => closed (x := Y) (S := (M.commutant : Set (H →L[ℂ] H))) (fun _ hu _ hv => sub_mem hu hv) h.remote j i
  rw [he]
  refine (split a).estimate _ _ _ (fun _ hu _ hv => sub_mem hu hv) h.remote h.remote ?_
  intro i j u v hij hi hj
  by_cases hn : n ≤ j
  · exact mixed a hf hp (hM _ _) (hM _ _) (h.fit hi hk.2) (h.tiny hn hj hk.2) h.positive
  have hn' : n ≤ i := by have := hk.1; omega
  rw [pair,symmetry a ⟨_,hM i u,rfl⟩ ⟨_,hM j v,rfl⟩]
  exact mixed a hf hp (hM _ _) (hM _ _) (h.fit hj hk.2) (h.tiny hn' hi hk.2) h.positive

theorem Grid.estimate (h : Grid M Ω Y n r t) (a : Affine M Ω F)
    (hf : Price M Ω F P r) (hp : 0 ≤ P) (hk : k ∈ Icc (2*n) (4*n))
    (f : ℕ → ℝ) (he : ∀ i ≤ 4*n, |f i - F (Y i Ω)| ≤ B) :
    |(fwdDiff (1:ℕ))^[k] f 0| ≤ 2^k*B + 2^k*(4*P*(t*(2^k)^2)) := by
  let g := fun i => F (Y i Ω)
  have hh := error f g 0 k (B := B) fun i hi => by
    rw [Real.norm_eq_abs]
    exact he _ (hi.2.trans (by simpa using hk.2))
  rw [Real.norm_eq_abs] at hh
  have hd := (abs_sub_abs_le_abs_sub _ _).trans hh
  have hv := h.value a hf hp hk
  dsimp only [g] at hd
  linarith only [hd,hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Difference
end
