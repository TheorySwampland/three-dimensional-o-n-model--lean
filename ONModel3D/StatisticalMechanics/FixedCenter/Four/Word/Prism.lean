module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Pressure
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Harmonic.Result

/-! The moment estimate on prisms, uniform over the labels of the graph,
the words, and the observation time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word

open Filter Four.Stream
open Large (side action prismMap)
open scoped Topology

variable {N : ℕ+} {a b : Fin N} {β d e : ℝ}

theorem on_prism (hN : 8 ≤ N.val) (hβ : 0 < β) (hp : Four.PressureBound β a b)
    (hab : a ≠ b) (hd : 0 < d) (hd' : d < Four.r)
    (he : 0 < e) (he' : e < Four.harmonic) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ v in 𝓝[>] (0 : ℝ), ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      ∀ {E : Type} [Fintype E] [DecidableEq E] (G : Graph N (Five.Prism.Site (side n) (side j)) E),
        G.β = β → G.H = action β (prismMap (side n) (side j)) →
          Pressure G 1 m d C v ∧ Pressure G 2 m e C v := by
  obtain ⟨C, hC, h⟩ := Harmonic.bound hN hβ hp hab
  refine ⟨C + (m + 1 : ℝ), by positivity, ?_⟩
  filter_upwards [eventually_shift N 1 m hβ hd hd', eventually_shift N 2 m hβ he he']
    with v h₁ h₂
  obtain ⟨hv, hv₁, hv₂, hv₃⟩ := h₁
  obtain ⟨_, hv₄, hv₅, hv₆⟩ := h₂
  filter_upwards [h _ hv₁ hv₂, h _ hv₄ hv₅] with j hj hj'
  filter_upwards [hj, hj'] with n hn hn' E _ _ G hβ' hH
  have hv' : Scale G.β m v := hβ' ▸ hv
  constructor
  · refine pressure_of_log (r := Four.r) hC (hd'.le.trans (by norm_num [Four.r])) hv'
      (by rw [hβ']; exact hv₃) ?_
    rw [hH, hβ']
    exact (hn _ _ _ _ G.axes).1
  · refine pressure_of_log (r := Four.harmonic) hC
      (he'.le.trans (by norm_num [Four.harmonic, Four.eta, Four.alpha, Four.Q])) hv'
      (by rw [hβ']; exact hv₆) ?_
    rw [hH, hβ']
    exact (hn' _ _ _ _ G.axes).2

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
