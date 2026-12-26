module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Summed

/-! The three moment bounds for every covered rectangular block of the heat. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open MeasureTheory Filter Ladder Report Finset Endpoint


variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {K J R m n : ℕ} {κ A s w : ℝ} {P : Protocol ↥(slab s w R) K}
  {ι : Type} [Fintype ι] {𝒯 : Test i j ν R (firstOrder κ n) J A P ι}
  {g : ℕ → Record K → SpinConfiguration N → ℝ}
  {E : Setup 𝒯 g m (pairRadius κ n)} {S : Low.Stop E.board.T}
  {act : ℕ → Record K → Prop} {γ : Fin K → Record K → ℝ}
  {p δ d D C B X l ζ C₀ a H : ℝ}

/-- The first inequality of positive/controller.md (5) for one choice of the
strong labels. -/
theorem estimate (hκ : 0 < κ) (hκ' : κ ≤ 1) (hA : 1 ≤ A) (hp : Board.Fitted p)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/1000) (d D l : ℝ)
    (hζ : 0 < ζ) (hζ' : ζ ≤ 1/1000) (hC₀ : 1 ≤ C₀)
    (ha : 0 ≤ a) (hC : 0 ≤ C) (hH : 0 ≤ H) (b : Mode) :
    ∃ X > 0, ∀ᶠ n : ℕ in atTop, Estimated n κ A p δ d D l ζ C₀ a C H X b := by
  have hq : 2 ≤ b.order p := by
    obtain ⟨r,hr,he⟩ := hp b
    rw [he]
    linarith [show (1:ℝ) ≤ r by exact_mod_cast hr]
  obtain ⟨U,hU,Z,hZ,h⟩ := Setup.applied_of_current hA hζ hζ' hC₀ hq
  obtain ⟨X,hX,h₁⟩ := Board.controlled hp b C ha hH
  obtain ⟨u,h₂⟩ := pay_all hκ A d D hδ hδ' hζ C hU.le
  have h₃ := Board.speed_nonneg l
  refine ⟨Board.speed l * X + 1 + 2*Z*X,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,h₂] with n hn hs
  intro N i j ν K J R m s w P ι _ 𝒯 g E S act γ B hc hb hl hd I I'
  have h₄ := h₁ hb (radius_le hκ hn) hd
  refine le_trans (hc.sum hZ.le h₄ hl hs I I' ?_) (mul_le_mul_of_nonneg_right
    (sum_price l hκ' hn hZ.le (zero_le_one.trans hX))
    (b.size_pos (zero_lt_one.trans_le hb.hB) _ _ _).le)
  obtain ⟨δ₀,hδ₀,hδ₀',h₀,hf⟩ := hc.safe
  obtain ⟨ℓ,hr⟩ := hc.layout
  obtain ⟨step,Y,τ,y,c,C',hfaces⟩ := hc.faces
  intro t
  have h₅ := (𝒯.range t.1).1
  exact h hf hδ₀ hδ₀' h₀ hr (count_faces hfaces.site) hC hb.major h₄ t
    (level u (𝒯.order t.1)) _ (hs.paid _ h₅) (hs.base _ h₅)
    (hs.jump _ h₅ E.board.Λ rfl rfl) I I'

theorem Estimated.mono {Y : ℝ} {b : Mode} (h : Estimated n κ A p δ d D l ζ C₀ a C H X b)
    (hn : 1 ≤ n) (hxy : X ≤ Y) : Estimated n κ A p δ d D l ζ C₀ a C H Y b := by
  intro N i j ν K J R m s w P ι _ 𝒯 g E S act γ B hc hb hl hd I I'
  exact (h hc hb hl hd I I').trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hxy (radius_pos κ hn).le)
    (b.size_pos (zero_lt_one.trans_le hb.hB) _ _ _).le)

theorem all_estimates (hκ : 0 < κ) (hκ' : κ ≤ 1) (hA : 1 ≤ A) (hp : Board.Fitted p)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/1000) (d D l : ℝ)
    (hζ : 0 < ζ) (hζ' : ζ ≤ 1/1000) (hC₀ : 1 ≤ C₀)
    (ha : 0 ≤ a) (hC : 0 ≤ C) (hH : 0 ≤ H) :
    ∃ X > 0, ∀ᶠ n : ℕ in atTop, ∀ b, Estimated n κ A p δ d D l ζ C₀ a C H X b := by
  have he := estimate hκ hκ' hA hp hδ hδ' d D l hζ hζ' hC₀ ha hC hH
  obtain ⟨x,hx,h₁⟩ := he .left
  obtain ⟨y,hy,h₂⟩ := he .right
  obtain ⟨z,hz,h₃⟩ := he .both
  refine ⟨x+y+z,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,h₁,h₂,h₃] with n hn h₁ h₂ h₃ b
  cases b
  · exact h₁.mono hn (by linarith)
  · exact h₂.mono hn (by linarith)
  · exact h₃.mono hn (by linarith)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end
