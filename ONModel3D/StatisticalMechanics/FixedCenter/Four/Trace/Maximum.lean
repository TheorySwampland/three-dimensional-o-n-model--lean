module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Trace.Fixed

/-! A reflection through the first site gives an additive bound by
the partition and one other insertion of the second multiplier. Taking a
maximum over pairs closes the estimate even for odd separations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trace

open MeasureTheory PhaseDiagram LeeYang
open Large.Spectrum (Mirror)
open scoped ComplexConjugate

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] {p : Site →+ T}
  (R : Mirror p 0) (β : ℝ) (i j : Fin N) (t : ℝ)
  {x y : T} {f g : Spin N → ℂ}

theorem read_swap (p : Site →+ T) (x y : T) (f g : Spin N → ℂ) :
    read β i j t p x y (fun s => conj (f s)) (fun s => conj (g s)) =
      read β i j t p y x g f := by
  simp only [read, starRingEnd_self_apply]
  simp only [mul_comm (conj _) (g _)]

theorem reflect_le (hR : NoCross R) (hx : R.map x = x) (y : T)
    (hf : Continuous f) (hg : Continuous g) (hF : ∀ s, ‖f s‖ ≤ 1) :
    2 * ‖read β i j t p x y f g‖ ≤
      Z β p i j t + ‖read β i j t p (R.map y) y g g‖ := by
  have hx' := mem_of_fixed R hx
  rcases R.cover y with hy | hy
  · have hf' : Continuous fun s => conj (f s) := Complex.continuous_conj.comp hf
    have hg' : Continuous fun s => conj (g s) := Complex.continuous_conj.comp hg
    have h := form_le R (continuous_wrap R β i j t y hg') (continuous_wrap R β i j t x hf')
      (dependsOn_wrap R β i j t hy _) (dependsOn_wrap R β i j t hx' _)
    have h1 := fixed_le R β i j t hR hx hf' (by simpa only [Complex.norm_conj] using hF)
    refine le_trans ?_ (add_le_add h1 (Complex.re_le_norm _))
    rw [read_wrap R β i j t hR, read_wrap R β i j t hR y y, read_swap, read_swap,
      hx, add_comm] at h
    exact h
  · have h := form_le R (continuous_wrap R β i j t x hf) (continuous_wrap R β i j t _ hg)
      (dependsOn_wrap R β i j t hx' _) (dependsOn_wrap R β i j t hy _)
    have h1 := fixed_le R β i j t hR hx hf hF
    refine le_trans ?_ (add_le_add h1 (Complex.re_le_norm _))
    rw [read_wrap R β i j t hR, read_wrap R β i j t hR (R.map y) (R.map y),
      R.involutive] at h
    exact h

theorem diagonal_le (hp : HasMirrors p) (x y : T) (hg : Continuous g)
    (hG : ∀ s, ‖g s‖ ≤ 1) :
    ‖read β i j t p x y g g‖ ≤ Z β p i j t := by
  let D (z : T × T) := ‖read β i j t p z.1 z.2 g g‖
  obtain ⟨⟨a,b⟩, _, h⟩ := Finset.exists_max_image Finset.univ D Finset.univ_nonempty
  obtain ⟨R, hR, ha⟩ := hp a
  have h1 := reflect_le R β i j t hR ha b hg hg hG
  have h2 := h (R.map b,b) (Finset.mem_univ _)
  refine (h (x,y) (Finset.mem_univ _)).trans ?_
  dsimp only [D] at h2 ⊢
  linarith only [h1, h2]

theorem read_le (hp : HasMirrors p) (x y : T) (hf : Continuous f) (hg : Continuous g)
    (hF : ∀ s, ‖f s‖ ≤ 1) (hG : ∀ s, ‖g s‖ ≤ 1) :
    ‖read β i j t p x y f g‖ ≤ Z β p i j t := by
  obtain ⟨R, hR, hx⟩ := hp x
  have h1 := reflect_le R β i j t hR hx y hf hg hF
  have h2 := diagonal_le β i j t hp (R.map y) y hg hG
  linarith only [h1, h2]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trace
end
