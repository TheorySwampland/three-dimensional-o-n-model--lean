module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Zero.Sparse

/-! Polynomial estimates for zero-field blocks. The exponent of the exceptional
cost and the final order threshold are independent of the record exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset MeasureTheory Table.Partition Filter

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {R r k : ℕ} {A s w c B C K : ℝ} {p : ℤ}

/-- At this order the original small constant of the geometric bound has been
absorbed by the power of the order. -/
structure Prior (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (A K : ℝ) (R r : ℕ) : Prop where
  large : 30000 ≤ A
  cost : A ≤ K
  signed : ∃ C : ℝ, 1 ≤ C ∧ C ≤ r ∧ Signed i j ν R C
  high : ∀ (J : Type) [Fintype J] [DecidableEq J], 4 ≤ Fintype.card J →
    Fintype.card J ≤ 2*r → ∀ T : Finset J,
      rect (strip ((r:ℝ)^(3-A)) R T) (baseJet i j ν R) ≤
        (r:ℝ)^(-500*Fintype.card J + K*T.card)

theorem high_cost (hB : 1 ≤ B)
    (hc : 3*B+500 ≤ (A-3)*c) (hr : 2 ≤ r) (hC : 1 ≤ C) (hC' : C ≤ r)
    (hk : k ≤ 2*r) (t : ℕ) :
    (C*k)^(B*k) * ((r:ℝ)^(3-A))^(c*k - B*t) ≤
      (r:ℝ)^(-500*k + (A*B)*t) := by
  have hr₂ : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hr₁ : (1:ℝ) ≤ r := by linarith
  have hr₀ := zero_lt_one.trans_le hr₁
  have hk' : (k:ℝ) ≤ 2*r := by exact_mod_cast hk
  have hk₀ := Nat.cast_nonneg (α := ℝ) k
  have h₁ : C*k ≤ (r:ℝ)^3 := by
    refine (mul_le_mul hC' hk' hk₀ hr₀.le).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hr₂ (sq_nonneg (r:ℝ))]
  refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) h₁
    (by positivity : 0 ≤ B*k)) (by positivity : 0 ≤ ((r:ℝ)^(3-A))^(c*k - B*t))).trans ?_
  rw [← Real.rpow_natCast (r:ℝ) 3,← Real.rpow_mul hr₀.le,← Real.rpow_mul hr₀.le,
    ← Real.rpow_add hr₀]
  refine Real.rpow_le_rpow_of_exponent_le hr₁ ?_
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hc hk₀,
    mul_nonneg (by linarith : 0 ≤ B) (Nat.cast_nonneg (α := ℝ) t)]

theorem prior (h : Setting β ν i j) :
    ∃ A₀ : ℝ, ∀ A ≥ A₀, ∃ K : ℝ, ∃ η₁ > 0, ∀ η : ℝ, 0 < η → η ≤ η₁ →
      ∀ C₀ : ℝ, ∃ r₀ : ℕ, Late i j ν η C₀ fun R => ∀ r ≥ r₀, r ≤ lastOrder A R →
        ∀ s w : ℝ, w ≤ 1/8 → ∀ p : ℤ, Possible (slab s w R) A R r p →
          Region s w A R r p ∧ Prior i j ν A K R r := by
  obtain ⟨c,hc,B,hB,η₁,hη₁,hsp⟩ := sparse h
  refine ⟨max 30000 ((3*B+500)/c+3),fun A hA => ?_⟩
  obtain ⟨hA,hc'⟩ := max_le_iff.mp hA
  have h₁ : 3*B+500 ≤ (A-3)*c := (div_le_iff₀ hc).mp (by linarith)
  refine ⟨A*B,min η₁ (1/10000),by positivity, fun η hη hη' C₀ => ?_⟩
  obtain ⟨C,hC,R₀,hR₀⟩ := hsp η hη (le_min_iff.mp hη').1 C₀
  obtain ⟨D,hD,hD'⟩ := signed h hη (le_min_iff.mp hη').2 C₀
  obtain ⟨r₀,hr₀⟩ := eventually_atTop.mp (region (show 10 ≤ A by linarith))
  refine ⟨max r₀ ⌈max C D⌉₊,max R₀ 16,fun R hR hrec r hr hl s w hw p hp => ?_⟩
  obtain ⟨hR₀',hR⟩ := max_le_iff.mp hR
  have hh := hr₀ r ((le_max_left _ _).trans hr) R hR hl s w hw p hp
  have h₂ : max C D ≤ r := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr ((le_max_right _ _).trans hr))
  refine ⟨hh,hA,le_mul_of_one_le_right (by linarith) hB,⟨D,hD,(le_max_right _ _).trans h₂,
    hD' R (by omega) hrec⟩,fun J _ _ hJ hJ' T => ?_⟩
  exact (hR₀ R hR₀' hrec _ hh.range.1 hh.range.2 J hJ T).trans
    (high_cost hB h₁ ((by norm_num : 2 ≤ 216).trans hh.large) hC
      ((le_max_left _ _).trans h₂) hJ' _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
