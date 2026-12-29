module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Basic

/-! # Concatenation and closure of plates with pressure bounds -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate

open Matrix
open Chess (openPath)
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator


variable {I : Type*} [Fintype I] [DecidableEq I]
  {N : ℕ} {K : Matrix I I ℂ} {a b : ℤ} {p : ℝ}
  {h k : ℕ} {f g : (ZMod N → I) → ℂ}

/-- A pressure allowance per edge for an open piece of a periodic experiment. -/
def Bounded (K : Matrix I I ℂ) (p : ℝ) (a : ℤ) (h : ℕ)
    (f : (ZMod N → I) → ℂ) : Prop :=
  ∃ A, Realizes K a h f A ∧ ‖A‖ ≤ Real.exp (h*p)

theorem Bounded.of_read (F : (Fin (h+1) → I) → ℂ) (he : ∀ x, f x = F (read x a h))
    (hF : ‖openPath K h F‖ ≤ Real.exp (h*p)) : Bounded K p a h f :=
  ⟨_,⟨F,he,rfl⟩,hF⟩

theorem Bounded.mul (hf : Bounded K p a h f) (hg : Bounded K p b k g)
    (hb : b = a+h) : Bounded K p a (h+k) (f*g) := by
  obtain ⟨A,ha,hA⟩ := hf
  obtain ⟨B,he,hB⟩ := hg
  refine ⟨A*B,ha.mul he hb,(norm_mul_le _ _).trans ?_⟩
  rw [Nat.cast_add,add_mul,Real.exp_add]
  exact mul_le_mul hA hB (norm_nonneg _) (Real.exp_pos _).le

theorem Bounded.offset (hf : Bounded K p a h f) (hab : (a : ZMod N) = b) :
    Bounded K p b h f := by
  obtain ⟨A,ha,hA⟩ := hf
  exact ⟨A,ha.offset hab,hA⟩

theorem Bounded.blank [Nonempty I] (he : ∀ i j, K i j ≠ 0)
    (hp : ‖K‖ ≤ Real.exp p) (a : ℤ) (h : ℕ) : Bounded (N := N) K p a h 1 := by
  refine ⟨_,Realizes.blank K he a h,(norm_pow_le _ _).trans ?_⟩
  rw [Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) hp h

theorem Bounded.iterate [Nonempty I] (he : ∀ i j, K i j ≠ 0)
    (hp : ‖K‖ ≤ Real.exp p) (F : ℕ → (ZMod N → I) → ℂ) (a : ℤ) (h u : ℕ)
    (hf : ∀ i < u, Bounded K p (a + ((i*h:ℕ):ℤ)) h (F i)) :
    Bounded K p a (u*h) (∏ i ∈ Finset.range u, F i) := by
  induction u with
  | zero =>
    rw [zero_mul,Finset.range_zero,Finset.prod_empty]
    exact Bounded.blank he hp _ _
  | succ u ih =>
    rw [Nat.succ_mul,Finset.prod_range_succ]
    exact (ih fun i hi => hf i (by omega)).mul (hf u (by omega)) rfl

theorem Bounded.trace [NeZero N] (hf : Bounded K p a h f) (he : ∀ i j, K i j ≠ 0)
    {r : ℕ} (hlen : h+r = N)
    (hT : ∀ A : Matrix I I ℂ, ‖(K^r * A).trace‖ ≤ Real.exp (r*p) * ‖A‖) :
    ‖total K f‖ ≤ Real.exp (N*p) := by
  obtain ⟨A,ha,hA⟩ := hf
  have hh := (ha.mul (Realizes.blank K he (a+h) r) rfl).trace hlen
  rw [mul_one,Matrix.trace_mul_comm] at hh
  rw [hh]
  refine (hT A).trans ((mul_le_mul_of_nonneg_left hA (Real.exp_pos _).le).trans_eq ?_)
  rw [← Real.exp_add,← add_mul,← Nat.cast_add,add_comm r h,hlen]

theorem Realizes.two_gaps [NeZero N] {A B : Matrix I I ℂ}
    (he : ∀ i j, K i j ≠ 0) (hf : Realizes K a h f A) (hg : Realizes K b k g B)
    {u v : ℕ} (hb : b = a+h+v) (hlen : u+h+v+k = N) :
    total K (f*g) = (K^u * (A * (K^v * B))).trace := by
  have h₁ := (Realizes.blank K he (a-u) u).mul hf (by omega)
  have h₂ := (Realizes.blank K he (a+h) v).mul hg hb
  have h₃ := (h₁.mul h₂ (by omega)).trace (by omega)
  rw [one_mul,one_mul,mul_assoc] at h₃
  exact h₃

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate
end
