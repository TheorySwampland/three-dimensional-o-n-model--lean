module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Entropy.Move.Control

/-!
# Four applications of quantitative propagation

The second, third and fourth extensions each have length `n`. The first
extension is the only one to cost a factor of `p/n` in the exponent.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2 IsReflectionPositiveState shift translate)
open scoped Topology

namespace Move

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open WallGate

variable {L n m p q : ℕ} {A B : Set Site} {v : Site} {N : Normal}
    {c C M H M' : ℝ} {F : Site → ℝ}

theorem Ready.step (hr : Ready L n m M A B F) (hc : Returns (8*stride L) c C)
    (hm : 0 < m) (hmp : m ≤ p) (hpn : p ≤ n) (hview : View L n m p A B v N)
    (hq : 3 ≤ q) (hq' : q ≤ 8*stride L) (hM : 0 < M) (hMM : M ≤ M')
    (hH : 0 ≤ H) (hHn : H ≤ n)
    (ht : ∀ a, Range n q a → |F (a • N.v + v)| ≤ M' * Real.exp (-H)) :
    |F v| ≤ C * M' * Real.exp (-(c * ((p:ℝ) / n) * H)) := by
  have h := hc n p q (hm.trans_le hmp) hpn hq hq' M' H (hM.trans_le hMM) hH hHn _
    ((hr p hmp hpn v N hview).mono hMM) ht
  simpa only [zero_smul,zero_add] using h

theorem Ready.full (hr : Ready L n m M A B F) (hc : Returns (8*stride L) c C)
    (hm : 0 < m) (hmn : m ≤ n) (hview : View L n m n A B v N)
    (hq : 3 ≤ q) (hq' : q ≤ 8*stride L) (hM : 0 < M) (hMM : M ≤ M')
    (hH : 0 ≤ H) (hHn : H ≤ n)
    (ht : ∀ a, Range n q a → |F (a • N.v + v)| ≤ M' * Real.exp (-H)) :
    |F v| ≤ C * M' * Real.exp (-(c * H)) := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (hm.trans_le hmn).ne'
  simpa only [div_self hn,mul_one] using
    hr.step hc hm hmn le_rfl hview hq hq' hM hMM hH hHn ht

theorem detour (hr : Ready L n m M A B F) (hc : Returns (8*stride L) c C)
    (h₀ : 0 < c) (h₁ : c ≤ 1) (hC : 1 ≤ C)
    (hm : 0 < m) (hmp : m ≤ p) (hpn : p ≤ n)
    (hA : A ⊆ box ((L+1)*n)) (hB : B ⊆ box ((L+1)*n))
    {i j : Fin 3} (hij : i ≠ j) {b : ℤ} (hb : |b| ≤ ((L*n:ℕ):ℤ))
    (ha : ∀ x ∈ A, b + 4*p ≤ x i) (hy : ∀ y ∈ B, y i ≤ b)
    (hM : 0 < M) (hH : 0 ≤ H) (hHn : H ≤ n)
    (ht : ∀ v ∈ box (travel L*n), v i ≤ -(((2*L+8)*n:ℕ):ℤ) →
      |F v| ≤ M * Real.exp (-H)) :
    |F 0| ≤ C^4 * M * Real.exp (-(c^4 * ((p:ℝ)/n) * H)) := by
  have hmn := hmp.trans hpn
  have hs := stride_ge L
  have hC' : 0 < C := zero_lt_one.trans_le hC
  have hM₁ : M ≤ C*M := le_mul_of_one_le_left hM.le hC
  have hM₂ : M ≤ C*(C*M) := hM₁.trans (mul_le_mul_of_nonneg_left hM₁ hC'.le)
  have hM₃ : M ≤ C*(C*(C*M)) := hM₁.trans (mul_le_mul_of_nonneg_left hM₂ hC'.le)
  have h₁' : c*H ≤ (n:ℝ) := (mul_le_of_le_one_left hH h₁).trans hHn
  have h₂' : c*(c*H) ≤ (n:ℝ) := (mul_le_of_le_one_left (by positivity) h₁).trans h₁'
  have h₃' : c*(c*(c*H)) ≤ (n:ℝ) := (mul_le_of_le_one_left (by positivity) h₁).trans h₂'
  have h₄ (a) (hₐ : Range n (stride L) a) (s) (hₛ : Range n (4*stride L) s)
      (t) (hₜ : Range n (6*stride L) t) :
      |F (third hij a s t)| ≤ C*M * Real.exp (-(c*H)) := by
    apply hr.full hc hm hmn (view_back hij hmn hA hB hₐ hₛ hₜ)
      (q := 8*stride L) (by omega) le_rfl hM le_rfl hH hHn
    exact fun u hu => ht _ (fourth_box hij hₐ hₛ hₜ hu) (fourth_below hij hₐ hₛ hu t)
  have h₃ (a) (hₐ : Range n (stride L) a) (s) (hₛ : Range n (4*stride L) s) :
      |F (second hij a s)| ≤ C*(C*M) * Real.exp (-(c*(c*H))) :=
    hr.full hc hm hmn (view_axis hij hmn hA hB hₐ hₛ)
      (q := 6*stride L) (by omega) (by omega) hM hM₁ (by positivity) h₁' (h₄ a hₐ s hₛ)
  have h₂ (a) (hₐ : Range n (stride L) a) :
      |F (first i a)| ≤ C*(C*(C*M)) * Real.exp (-(c*(c*(c*H)))) :=
    hr.full hc hm hmn (view_plus hij hmn hA hB hₐ)
      (q := 4*stride L) (by omega) (by omega) hM hM₂ (by positivity) h₂' (h₃ a hₐ)
  have h₁'' := hr.step hc hm hmp hpn (view_start i hmp hpn hb ha hy)
    (q := stride L) (by omega) (by omega) hM hM₃ (by positivity) h₃'
    (fun a hₐ => by rw [add_zero]; exact h₂ a hₐ)
  refine h₁''.trans_eq ?_
  rw [show c * ((p:ℝ)/n) * (c*(c*(c*H))) = c^4 * ((p:ℝ)/n) * H by ring]
  ring

end Move

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse
end
