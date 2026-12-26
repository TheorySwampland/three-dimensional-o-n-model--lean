module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Local.Record
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Join.Test

/-! Use one and the same test throughout the selected segment of the protocol. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset MeasureTheory Report Deficit.Subspace Filter

variable {N : ℕ+} {β : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {A δ κ a B₁ B₂ : ℝ}

theorem triple_failure {r : ℕ} (hr : 3 ≤ r) (B : ℝ) :
    let u := (r:ℝ)^(-(max B 0 + 1))
    u + u + u ≤ (r:ℝ)^(-B) := by
  intro u
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  calc
    _ = 3*u := by ring
    _ ≤ r*u := mul_le_mul_of_nonneg_right hr' (by unfold u; positivity)
    _ = (r:ℝ)^(-(max B 0)) := by
      unfold u
      rw [mul_comm,← Real.rpow_add_one (by positivity : (r:ℝ) ≠ 0)]
      ring_nf
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg (le_max_left _ _))

theorem prepare (h : Setting β ν i j) (ht : Translation i j ν)
    (hA : 10 ≤ A) (hκ : κ ≤ a/(A+1)) (h₁ : 1 ≤ B₁) (h₂ : 1 ≤ B₂) (C B J : ℝ) :
    ∀ᶠ r : ℕ in atTop, ∀ (n : ℕ), 1 ≤ n → ∀ (R : ℕ) (s : ℝ) (p : ℤ),
      1 ≤ unit i j ν R → Region s ((n:ℝ)^(-a)) A R r p → Prior i j ν A C R r →
      Full i j ν A R r (2*500) B₁ → Full i j ν A R r 2 B₂ →
      ∀ {D : ℝ} {K m l b : ℕ} {P : Protocol ↥(slab s ((n:ℝ)^(-a)) R) K}
        {step : ↥(slab s ((n:ℝ)^(-a)) R) × Fin m ≃ Fin K},
      Short P step D R r p l b → Project i j ν P A δ (max B 0 + 1) J R r p l b →
      Local i j ν P A δ B (6*C+3*(B₁+5*(A+2))+9/2) (firstOrder κ n) R r p l b := by
  let V := max B 0 + 1
  have hV : 0 ≤ V := by unfold V; positivity
  obtain ⟨T,_,r₀,htr⟩ := ht A hA B₂ h₂ (max J 0) (le_max_right _ _) V hV
  let W := B₁+5*(A+2)
  have hW : 0 ≤ W := by unfold W; linarith
  let U := 6*W+2+max V 0
  have hU : 0 ≤ U := by unfold U; positivity
  let M := max (max C T) (max (3*(12*C+U+8)+1) 1)
  have hC : C ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hT : T ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hM : 3*(12*C+U+8)+1 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM₁ : 1 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hm : 0 ≤ 3*Center.pay M := by unfold Center.pay; linarith
  filter_upwards [eventually_ge_atTop r₀,stable h hC hT hU hM,Far.absorbs hA hκ hm]
    with r hr hg ha n hn R s p hY hh hz hf hf' D K m l b P step hs hp
  obtain ⟨ζ,bad,hi,hzeta,hk,hl,hbad,hmean,hp⟩ := hp
  have hw := screened h hs hi hzeta hk
  have hq := hw.signal.regular ν.toMeasure
  have hd := htr r hr R s _ p hh hY hf' K b P ζ hw
  have hp' : Outside P (signal i j _) ν.toMeasure ((r:ℝ)^(-V)) (fun ξ =>
      ∀ k, l ≤ k → k ≤ b → Projected i j ν A R r p J
        (after P (signal i j _) ν.toMeasure k ξ)
        (passing P (signal i j _) ν.toMeasure k ξ ζ)) := ⟨bad,hbad,hmean,hp⟩
  have hprice := hf.price h (by norm_num) (by linarith) (by linarith)
    hh.large hh.radius hY hh.width hh.plane
  have hb := hprice.outside_budget (P := P) hq (by norm_num) hh.large hW V
  refine ⟨ζ,hi,hzeta,hk,hl,?_,?_⟩
  · refine ((hp'.both hd hq).both hb hq).mono
      (triple_failure ((by norm_num : 3 ≤ 216).trans hh.large) B) ?_
    intro ξ hξ
    exact hg hY hh hz hw (ha n hn R s p hh) hξ.1.1 hξ.1.2 hξ.2
  · rintro v rfl rfl
    exact small h hY hh hz hw hW hprice

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
