module

public import ONModel3D.StatisticalMechanics.LeeYang.Mark
public import ONModel3D.StatisticalMechanics.LeeYang.Heat
public import ONModel3D.StatisticalMechanics.LeeYang.Beam

/-! Stability of the product seed and of each wave evolution,
continuity/cone-heat.md, lines 51 and 89, and continuity/cone-source.md,
lines 48–83 and 105. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Filter MvPolynomial

variable {I : Type*} [Fintype I] {N : ℕ+} {a : Fin N}

def level (I : Type*) [Fintype I] (m : ℕ) : ℕ := Fintype.card I * (2*m)

def Stable (a : Fin N) (P : ℕ → MvPolynomial (Axis I N) ℝ) : Prop :=
  ∀ m : ℕ, 0 < m → (P m).IsHomogeneous (level I m) ∧
    ∀ e ∈ future I a, (P m).HyperbolicAt e

theorem stable_initial (I : Type*) [Fintype I] (a : Fin N) : Stable a (initial I a) := by
  intro m hm
  constructor
  · simpa only [initial, level, Finset.sum_const, Finset.card_univ, smul_eq_mul] using
      IsHomogeneous.prod Finset.univ (siteSeed a m) (fun _ : I => 2*m)
        (fun i _ => siteSeed_homogeneous a m i)
  · exact fun _ he => hyperbolic_prod _ _ fun i _ => hyperbolic_siteSeed hm he i

theorem tendsto_level (I : Type*) [Fintype I] [Nonempty I] :
    Tendsto (level I) atTop atTop :=
  tendsto_atTop_mono (f := id) (fun m => (Nat.le_mul_of_pos_left m (by decide : 0 < 2)).trans
    (Nat.le_mul_of_pos_left _ Fintype.card_pos)) tendsto_id

theorem Stable.evolve {E : Type*} [Fintype E] {P : ℕ → MvPolynomial (Axis I N) ℝ}
    {b : Axis I N → ℝ} {v : E → Axis I N → ℝ} (h : Stable a P)
    (hv : ∀ i, v i none = 0) (hn : directions b v ⊆ causal I a)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    Stable a (fun m => LeeYang.evolve (level I m) none b v 0 τ (P m)) := by
  intro m hm
  by_cases hc : Fintype.card I = 0
  · simpa [level, hc, LeeYang.evolve] using h m hm
  have hd : 2 ≤ level I m :=
    (Nat.le_mul_of_pos_right 2 hm).trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hc))
  obtain ⟨hh, hp⟩ := h m hm
  refine ⟨evolve_homogeneous _ _ _ _ _ hd hh, fun e he => ?_⟩
  refine hyperbolic_evolve hd hh (convex_future I a) (fun _ hx => hx.1) hp hv hτ he ?_
  rintro u hu _ ⟨w, hw, rfl⟩
  rw [add_right_comm]
  exact causal_add_future (hn ⟨w, hw, rfl⟩) (future_smul he hu)

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
