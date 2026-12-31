module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Pole.Forward

/-! The leading radial column determines both the recovered critical term and its value against any measured outer word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole

open Network.Flow (Channel)
open Filter Finset
open scoped Topology Ring InnerProductSpace


open Matrix Module
open scoped Classical

variable {ι σ τ J : Type} [CommRing J] [Algebra ℝ J] {p : ℕ}

theorem Polynomial.eq_zero {x : ℕ → ι → J} (h : Polynomial p x)
    (hp : p ≠ 0) (ht : ∀ i (μ : Dual ℝ J), Tendsto (fun n => μ (x n i)) atTop (𝓝 0)) :
    x = 0 := by
  obtain ⟨d,hd⟩ := h
  induction d generalizing x with
  | zero => exact hd
  | succ d ih =>
    rw [Function.iterate_succ_apply] at hd
    have hz : delta p x = 0 := by
      refine ih ?_ hd
      intro i μ
      simpa only [delta,Pi.sub_apply,map_sub,Function.comp_apply,sub_zero] using
        ((ht i μ).comp (tendsto_add_atTop_nat p)).sub (ht i μ)
    have he (n) : x (n+p) = x n := sub_eq_zero.mp (congrFun hz n)
    funext n i
    change x n i = 0
    apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
    intro μ
    have hh : Near (fun n => μ (x n i)) (fun _ => 0) := by
      unfold Near
      simp only [sub_zero]
      exact ht i μ
    exact hh.periodic hp (fun k => by rw [he]) (fun _ => rfl) n

variable [Fintype ι] [Fintype τ] [DecidableEq τ] [FiniteDimensional ℝ J]
    {K : ℕ → Matrix ι ι J} {X : Matrix ι τ J} {A T : Matrix τ τ J}
    {P : Matrix τ ι J} {ρ : J →ₐ[ℝ] ℝ} {M : ℕ}

/-- The formal conditions on an implicit solution and its real residue. -/
structure Regular (ρ : J →ₐ[ℝ] ℝ) (p : ℕ) (P : Matrix τ ι J)
    (K : ℕ → Matrix ι ι J) (X : Matrix ι τ J) (A T : Matrix τ τ J) : Prop where
  positive : p ≠ 0
  nil : ∃ M : ℕ, (RingHom.ker ρ.toRingHom)^M = ⊥
  initial : A.map ρ = 1
  inverse : A*T = 1
  projected : P*X = 1
  decay : Decays K
  simple : Simple (fun j => realMatrix ρ (K j)) (realMatrix ρ P) p
  equation : Resolves K X A X

variable {y c : ℕ → ι → J} {v d : ℕ → σ → J}
    (h : Regular ρ p P K X A T)
include h

theorem Regular.fixed (hy : Solves K y y) (hc : Critical p y c) :
    c = forward T X (P *ᵥ c 0) := by
  obtain ⟨N,hN⟩ := h.nil
  refine solved ρ hN hy h.decay.cost hc h.simple
    (polynomial_forward hN h.initial h.inverse p _ _)
    (h.equation.solves h.decay hN h.initial h.inverse _) ?_
  rw [forward,pow_zero,one_mulVec,mulVec_mulVec,h.projected,one_mulVec]

theorem Regular.external {U : ℕ → Matrix σ ι J} {Y : Matrix σ τ J}
    (hy : Solves K y y) (hc : Critical p y c) (hd : Critical p v d)
    (hU : Decays U) (hY : Resolves U X A Y) (hv : Solves U y v) :
    d = forward T Y (P *ᵥ c 0) := by
  obtain ⟨N,hN⟩ := h.nil
  have h₀ := hv.extract hU.cost hc hd
  rw [h.fixed hy hc] at h₀
  have h₁ := hY.solves hU hN h.initial h.inverse (P *ᵥ c 0)
  apply sub_eq_zero.mp
  refine (hd.finite.sub (polynomial_forward hN h.initial h.inverse p Y _)).eq_zero h.positive ?_
  intro i μ
  simp only [Pi.sub_apply,map_sub]
  exact (h₀ i μ).symm.trans (h₁ i μ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole
end
