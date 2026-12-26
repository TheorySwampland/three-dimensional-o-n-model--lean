module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Count

/-! Absorbing the layer count and the cost of large components in the signed mirror moment,
deficit-mirror.md, L4 and L13. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror

open Finset

open MeasureTheory

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The large-component gain `δ` must be uniform down to small positive cell exponents.
The fixed-depth coefficient is summed over all endpoint positions with its signs. -/
def ComponentEstimate (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∃ κ > (0:ℝ), ∃ s > (0:ℝ), ∃ C ≥ (1:ℝ), ∃ δ > (0:ℝ), ∃ K : ℕ, ∃ η₁ > (0:ℝ),
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ k : ℕ, ∀ b : ℝ, ∀ η : ℝ, 0 < η → η ≤ η₁ →
      ∀ C₀ : ℝ, ∃ P ≥ (1:ℝ), ∃ N₀ : ℕ, Late i j ν η C₀ fun R =>
        ∀ g W : ℕ, 1 ≤ g → 1 ≤ W → N₀ * W ≤ R → (W:ℝ) * (R/W:ℝ)^(-s) ≤ g →
          ∀ B f n : ℕ, ((f+n : ℕ) : ℝ) ≤ (R/W:ℝ)^κ → ∀ A : Layout B f, A.Good g W R k K ε b →
            ∀ r : Fin n → Fin B, ∀ D : Finset (Tag f n), D.Nonempty →
              |A.block i j ν R K r D| ≤ allowance C δ (R/W)
                (P * (R/W:ℝ)^(C*(ε+η))) ((R/W:ℝ)^C) #D #(D ∩ A.except n)

theorem absorb_count {B f n t : ℕ} {s ε η X C P : ℝ} (hX : 1 ≤ X)
    (hs : 0 < s) (he : 0 < ε) (hη : 0 < η) (hP : 1 ≤ P)
    (hB : (B:ℝ) ≤ layerCost s ε * X^ε) :
    (B:ℝ)^n * ((27*(P * X^(C*(ε+η))))^(f+n) * half (f+n) * (X^C)^t) ≤
      (27*P*layerCost s ε)^(f+n) * half (f+n) *
        X^((C+1) * ((ε+η)*((f+n : ℕ):ℝ) + t)) := by
  have hx := zero_lt_one.trans_le hX
  have hp := zero_lt_one.trans_le hP
  have hL := layerCost_ge hs.le he
  have hh := half_pos (f+n)
  have h₁ : (1:ℝ) ≤ layerCost s ε * X^ε :=
    one_le_mul_of_one_le_of_one_le hL (Real.one_le_rpow hX he.le)
  have h₂ := (pow_le_pow_left₀ (Nat.cast_nonneg B) hB n).trans
    (pow_le_pow_right₀ h₁ (show n ≤ f+n by omega))
  refine (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans ?_
  have h₃ : (X^ε)^(f+n) * (X^(C*(ε+η)))^(f+n) * (X^C)^t ≤
      X^((C+1) * ((ε+η)*((f+n : ℕ):ℝ) + t)) := by
    rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_mul_natCast hx.le, ← Real.rpow_mul_natCast hx.le,
      ← Real.rpow_add hx, ← Real.rpow_add hx]
    exact Real.rpow_le_rpow_of_exponent_le hX (by
      have := mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) (f+n))
      linarith [Nat.cast_nonneg (α := ℝ) t])
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₃ (by positivity))
  simp only [mul_pow]
  ring

/-- Reduction to fixed-depth connected coefficients. -/
theorem mirror_moment_of_component {β : ℝ} (h : Setting β ν i j)
    (hc : ComponentEstimate i j ν) : MirrorMoment i j ν := by
  obtain ⟨κ,hκ,s,hs,C,hC,δ,hδ,K,η₁,hη₁,hc⟩ := hc
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  let κ' := min κ (δ/(C+1))
  have hκ' : 0 < κ' := by unfold κ'; positivity
  have hδ' : κ' * (C+1) ≤ δ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  refine ⟨κ',hκ',s,hs,C+1,by linarith,K,η₁,hη₁,fun ε he he' => ?_⟩
  obtain ⟨k,hk⟩ := hc ε he he'
  refine ⟨k,fun b η hη hη' C₀ => ?_⟩
  obtain ⟨P,hP,N₀,R₀,hR⟩ := hk b η hη hη' C₀
  have hL := layerCost_ge hs.le he
  refine ⟨27*P*layerCost s ε,one_le_mul_of_one_le_of_one_le (by linarith) hL,
    max 1 N₀,R₀,fun R hR₀ hrec g W hg hW hw hgap p B o S w d E a hL ha f n hm T l c u V H ho ht => ?_⟩
  have hw' : N₀ * W ≤ R := (Nat.mul_le_mul_right W (le_max_right _ _)).trans hw
  have hWR : W ≤ R := by
    simpa only [one_mul] using (Nat.mul_le_mul_right W (le_max_left 1 N₀)).trans hw
  have hX : (1:ℝ) ≤ R / (W:ℝ) :=
    (one_le_div (by exact_mod_cast hW)).2 (by exact_mod_cast hWR)
  let A : Layout B f := ⟨p,o,S,w,d,E,a,T,l,c,u,V,H⟩
  have hA : A.Good g W R k K ε b := ⟨hL,ha,ho,ht⟩
  have hm' := hm.trans (Real.rpow_le_rpow_of_exponent_le hX (show κ' ≤ κ from min_le_left _ _))
  have hb := hR R hR₀ hrec g W hg hW hw' hgap B f n hm' A hA
  have hsig := Current.signed h.state
  have hx := zero_lt_one.trans_le hX
  have hp := zero_lt_one.trans_le hP
  have h₁ := hA.count hsig.1 hsig.2.1 hX hC₀ hκ'.le hδ' hm (by positivity) (by positivity) hb
  rw [← Nat.cast_add]
  exact h₁.trans (absorb_count hX hs he hη hP (hA.layers_le hg hX hs.le he hgap))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror
end
