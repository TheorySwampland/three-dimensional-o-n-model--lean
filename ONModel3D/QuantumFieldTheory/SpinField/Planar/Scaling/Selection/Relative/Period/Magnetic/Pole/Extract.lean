module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Pole.History

/-! Project the direct feedback recurrence onto the arithmetic progressions of the critical exponent. Noncritical rates cannot contribute to the projected recurrence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole

open Network.Flow (Channel)
open Filter Finset
open scoped Topology Ring InnerProductSpace


open Module Matrix
open scoped Classical

variable {ι σ J : Type} [CommRing J] [Algebra ℝ J] {p : ℕ}
    {y c : ℕ → ι → J} {v d : ℕ → σ → J}

def Polynomial (p : ℕ) {E : Type} [AddCommGroup E] (y : ℕ → E) : Prop :=
  ∃ n : ℕ, (delta p)^[n] y = 0

structure Critical (p : ℕ) (y c : ℕ → ι → J) : Prop where
  finite : Polynomial p c
  rest : Rates p {1}ᶜ (y-c)

variable {E : Type} [AddCommGroup E] {x z : ℕ → E}

theorem delta_sub (p n : ℕ) (x z : ℕ → E) :
    (delta p)^[n] (x-z) = (delta p)^[n] x - (delta p)^[n] z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply',ih]
    funext i
    exact sub_sub_sub_comm _ _ _ _

theorem delta_zero (p n : ℕ) : (delta p)^[n] (0 : ℕ → E) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    funext i
    exact sub_self _

theorem Polynomial.sub (hx : Polynomial p x) (hz : Polynomial p z) : Polynomial p (x-z) := by
  obtain ⟨m,hm⟩ := hx
  obtain ⟨n,hn⟩ := hz
  refine ⟨m+n,?_⟩
  have hv : (delta p)^[m+n] x = 0 := by
    rw [add_comm,Function.iterate_add_apply,hm,delta_zero]
  rw [delta_sub,hv,Function.iterate_add_apply,hn,delta_zero,sub_self]

variable [Fintype ι] {A : ℕ → Matrix σ ι J}

theorem Solves.rates (h : Solves A y v) (p : ℕ) (S : Set ℝ) :
    Rates p S (history A y - v) := by
  intro i μ
  simp only [Pi.sub_apply,map_sub]
  exact .small (h i μ)

theorem Solves.sub (h : Solves A y v) (g : Solves A c d) : Solves A (y-c) (v-d) := by
  intro i μ
  simp only [history_sub,Pi.sub_apply,map_sub]
  exact (h i μ).sub (g i μ)

variable [FiniteDimensional ℝ J]

theorem Solves.extract (h : Solves A y v) (hA : FiniteCost A)
    (hy : Critical p y c) (hv : Critical p v d) : Solves A c d := by
  have hs : Rates p {1} (history A c - d) := by
    obtain ⟨m,hm⟩ := hy.finite
    obtain ⟨n,hn⟩ := hv.finite
    exact ((Rates.of_delta hm).history hA).sub (Rates.of_delta hn)
  have ht : Rates p {1}ᶜ (history A c - d) := by
    have hh := (h.rates p {1}ᶜ).sub ((hy.rest.history hA).sub hv.rest)
    rw [history_sub,sub_sub_sub_comm (history A y) (history A c),sub_sub_cancel] at hh
    exact hh
  intro i μ
  have hh := (hs i μ).disjoint (ht i μ) disjoint_compl_right
  simp only [Pi.sub_apply,map_sub] at hh
  exact hh

theorem solved {A : ℕ → Matrix ι ι J} [Fintype σ] (ρ : J →ₐ[ℝ] ℝ)
    {N : ℕ} (hn : (RingHom.ker ρ.toRingHom)^N = ⊥)
    (h : Solves A y y) (hA : FiniteCost A) (hy : Critical p y c)
    {P : Matrix σ ι J} (hs : Simple (fun j => realMatrix ρ (A j)) (realMatrix ρ P) p)
    {w : ℕ → ι → J} (hw : Polynomial p w) (hg : Solves A w w)
    (hz : P *ᵥ c 0 = P *ᵥ w 0) : c = w := by
  obtain ⟨m,hm⟩ := hy.finite.sub hw
  apply sub_eq_zero.mp
  refine formal_unique ρ hn hs hm ?_ ((h.extract hA hy hy).sub hg)
  rw [Pi.sub_apply,Matrix.mulVec_sub,hz,sub_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole
end
