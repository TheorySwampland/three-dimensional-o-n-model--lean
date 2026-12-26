module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Cost

/-! Use all test intervals in the moment estimate of each noise block. -/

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

/-- Deterministic and pre-step hypotheses used when summing the covering intervals. -/
structure SettingAt (E : Setup 𝒯 g m (pairRadius κ n)) (act : ℕ → Record K → Prop)
    (γ : Fin K → Record K → ℝ) (δ d D l : ℝ) : Prop where
  safe : ∃ δ₀, 0 < δ₀ ∧ δ₀ ≤ 1 ∧ 4+402/δ₀ ≤ A ∧ E.Safe act δ₀ D
  layout : ∃ ℓ, Layout E.board.Λ J ℓ δ
  cover : ∃ e, Cover 𝒯 d e
  faces : ∃ (step : ↥(slab s w R) × Fin m ≃ Fin K) (Y τ γ c C : ℝ),
    Faces P (signal i j _) ν.toMeasure step R Y τ γ c C
  speed : 0 ≤ l
  gain : ∀ k ξ, 0 ≤ γ k ξ ∧ γ k ξ ^ 2 ≤ l/m

theorem SettingAt.sum {u : ℕ} {U Z : ℝ} {b : Mode} (h : SettingAt E act γ δ d D l)
    (hZ : 0 ≤ Z) (h₁ : E.board.Controlled S act p δ B ζ C₀ X b)
    (h₂ : LowerBound S E.board.Q P.site m J E.board.Λ γ p δ B (radius κ n))
    (hp : PaidAll u n κ A d D δ ζ C U)
    (I I' : Mark R)
    (h₃ : ∀ a : Setup.Index 𝒯 m, S.chance.tree.moment (b.order p)
      (E.board.portion S I I' (Setup.rangeTest 𝒯 m a)) ≤
        (2*Z*X*rate u ζ (𝒯.order a.1)) * b.size δ B I I') :
    S.chance.tree.moment (b.order p) (fun ξ => E.board.stack I I' (S.time ξ) ξ) ≤
      (Board.speed l * pairRadius κ n * X + radius κ n + 2*Z*X * fee n) * b.size δ B I I' := by
  classical
  obtain ⟨step,Y,τ,y,c,C',hf⟩ := h.faces
  obtain ⟨e,hc⟩ := h.cover
  have hm : ∀ x, count E.board.site x K ≤ E.board.m := fun x => (count_faces hf.site x).le
  have hj : J ≤ 2*E.board.m := by change J ≤ 2*m; have := E.many; omega
  have h₄ := h₁.collect hm hj h.speed h.gain h₂ (E.covered hf hc I)
    (a := fun a => 2*Z*X*rate u ζ (𝒯.order a.1)) h₃
  have h₅ := hp.sum E hc step
  have hX := h₁.hX
  rw [← mul_sum] at h₄
  exact h₄.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left h₅ (by positivity))) (b.size_pos (zero_lt_one.trans_le h₁.hB) _ _ _).le)

def Estimated (n : ℕ) (κ A p δ d D l ζ C₀ a C H X : ℝ) (b : Mode) : Prop :=
  ∀ {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {K J R m : ℕ} {s w : ℝ} {P : Protocol ↥(slab s w R) K}
    {ι : Type} [Fintype ι] {𝒯 : Test i j ν R (firstOrder κ n) J A P ι}
    {g : ℕ → Record K → SpinConfiguration N → ℝ} {E : Setup 𝒯 g m (pairRadius κ n)}
    {S : Low.Stop E.board.T} {act : ℕ → Record K → Prop} {γ : Fin K → Record K → ℝ} {B : ℝ},
    SettingAt E act γ δ d D l → E.board.Budget S act p δ B a C H →
    LowerBound S E.board.Q P.site m J E.board.Λ γ p δ B (radius κ n) →
    DriftBound S E.board.Q P.site m J E.board.Λ act p δ B (radius κ n) ζ C₀ →
    ∀ I I', S.chance.tree.moment (b.order p) (fun ξ => E.board.stack I I' (S.time ξ) ξ) ≤
      X * radius κ n * b.size δ B I I'

theorem fee_radius (hκ : κ ≤ 1) (hn : 1 ≤ n) : fee n ≤ radius κ n := by
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1 ≤ (n:ℝ)) (by linarith)

theorem sum_price (l : ℝ) (hκ : κ ≤ 1) (hn : 1 ≤ n) {Z : ℝ}
    (hZ : 0 ≤ Z) (hX : 0 ≤ X) :
    Board.speed l * pairRadius κ n * X + radius κ n + 2*Z*X * fee n ≤
      (Board.speed l * X + 1 + 2*Z*X) * radius κ n := by
  have h₁ := mul_le_mul_of_nonneg_left (fee_radius hκ hn) (show 0 ≤ 2*Z*X by positivity)
  have h₂ := mul_nonneg (mul_nonneg (Board.speed_nonneg l) hX) (radius_pos κ hn).le
  unfold pairRadius
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end
