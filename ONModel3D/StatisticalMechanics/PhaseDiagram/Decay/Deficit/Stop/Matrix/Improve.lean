module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Start
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Diagonal

/-! Simultaneous improvement of the heat, the diagonal and the suborder test. -/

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

/-- The required improvement with all other provisional bounds available. -/
def Improve (n : ℕ) (κ A p δ d D l ζ C₀ c a C H : ℝ) : Prop :=
  ∀ {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {K J R m : ℕ} {s w : ℝ} {P : Protocol ↥(slab s w R) K}
    {ι : Type} [Fintype ι] {𝒯 : Test i j ν R (firstOrder κ n) J A P ι}
    {g : ℕ → Record K → SpinConfiguration N → ℝ} {E : Setup 𝒯 g m (pairRadius κ n)}
    {S : Low.Stop E.board.T} {act : ℕ → Record K → Prop} {γ : Fin K → Record K → ℝ} {B t : ℝ}
    (hp : 0 < p) (ht : 0 < t),
    SettingAt E act γ δ d D l → E.board.Budget S act p δ B a C H →
    E.board.Start δ (initialCost κ c n) →
    LowerBound S E.board.Q P.site m J E.board.Λ γ p δ B (radius κ n) →
    DriftBound S E.board.Q P.site m J E.board.Λ act p δ B (radius κ n) ζ C₀ →
    S.chance.tree.moment 1 (fun ξ => failure 𝒯 (S.time ξ) ξ) ≤ shrink κ n * t →
    ((E.board.price (fixed 𝒯) a S).tests hp δ ht).Better S.chance.tree B (shrink κ n)

theorem improve {c Y : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1) (hc : κ ≤ c) (hA : 1 ≤ A)
    (hp : Board.Fitted p) (hp' : 2 ≤ p) (hδ : 0 < δ) (hδ' : δ ≤ 1/1000)
    (d D l : ℝ) (hζ : 0 < ζ) (hζ' : ζ ≤ 1/1000) (hC₀ : 1 ≤ C₀)
    (hY : Board.Allowance Y) (hC : 0 ≤ C) (hH : 0 ≤ H) :
    ∀ᶠ n : ℕ in atTop, Improve n κ A p δ d D l ζ C₀ c (√Y*2) C H := by
  obtain ⟨X,hX,h⟩ := all_estimates hκ hκ' hA hp hδ hδ' d D l hζ hζ' hC₀
    (by positivity : 0 ≤ √Y*2) hC hH
  obtain ⟨Z,hZ,h₁⟩ := Board.diagonal_bound hY hp hp'
  filter_upwards [eventually_ge_atTop 1,h,price_small (A := Y) hκ hc hX hZ]
    with n hn h ⟨h₂,h₃⟩
  intro N i j ν K J R m s w P ι _ 𝒯 g E S act γ B t hp ht hset hb hw hl hd hf
  have h₄ := radius_pos κ hn
  have h₅ := zero_lt_one.trans_le hb.hB
  have hh (b : Mode) := h b hset hb hl hd
  refine Price.better hb.hB hp ht (fun I => ?_) (fun I I' b => ?_) hf (shrink_pos _ hn).le
  · have hx : S.chance.tree.moment (p/2) (fun ξ => E.board.stack I I (S.time ξ) ξ) ≤
        X * radius κ n * (B * I.size^δ)^2 := by
      refine (hh .both I I).trans_eq ?_
      rw [Mode.size]
      ring
    have hi := h₁ hb.stop hb.hB (mul_pos hX h₄).le h₄.le hw
      (initial_nonneg _ _ hn) hd I hx
    exact hi.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₃ h₅.le)
      (Real.rpow_nonneg I.size_pos.le _))
  · exact (hh b I I').trans (mul_le_mul_of_nonneg_right h₂ (b.size_pos h₅ _ _ _).le)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end
