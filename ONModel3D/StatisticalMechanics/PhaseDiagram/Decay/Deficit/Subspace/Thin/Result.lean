module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Thin.Price
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Thin.High
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Thin.Low
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Along

/-! All deterministic correction bounds from thin-region cumulants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset MeasureTheory Terminal Table.Partition Filter

variable {N : ℕ+} {β A ε b c B C d D K : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {R r k : ℕ} {p : ℤ} {M : Mesh A R r p ε}

/-- Deterministic corrections controlled by the thin-region cumulant
estimates. Only the square norm at order two requires a different argument. -/
structure Higher (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (P : Basis M k b) (K : ℝ) : Prop where
  top : ∀ E, Table.Symmetric.OpBound (0 : Fin 2) (fun x : Fin 2 → ↥(zone A R r p False) =>
    correction (state ν.toMeasure) E (signalAt i j ν R) (P.projected (signalAt i j ν R))
      ∅ fun a => (x a).val) ((r:ℝ)^(-200:ℝ))
  third : ∀ E, area A R r p (∅ : Finset (Fin 3))
    (correction (state ν.toMeasure) E (signalAt i j ν R) (P.projected (signalAt i j ν R)) ∅) ≤
      (r:ℝ)^(-50:ℝ)
  far : ∀ E, ∀ n, 2 ≤ n → n ≤ 3 → ∀ T : Finset (Fin n), T.Nonempty →
    area A R r p T (correction (state ν.toMeasure) E (signalAt i j ν R)
      (P.projected (signalAt i j ν R)) T) ≤ (r:ℝ)^(K * T.card)
  high : ∀ E, ∀ n, 4 ≤ n → n ≤ 2*r → ∀ T : Finset (Fin n),
    area A R r p T (correction (state ν.toMeasure) E (signalAt i j ν R)
      (P.projected (signalAt i j ν R)) T) ≤ (r:ℝ)^(-50 * n + K * T.card)

theorem Basis.rank_root (P : Basis M k b)
    (h : (Fintype.card P.Index:ℝ) ≤ (r:ℝ)^(2*A+6)) :
    Real.sqrt (Fintype.card P.Index) ≤ (r:ℝ)^(A+3) := by
  refine (Real.sqrt_le_sqrt h).trans_eq ?_
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg r)]
  congr 1
  ring

theorem Basis.higher (P : Basis M k b) (hl : LowInput i j ν M c C)
    (hh : HighInput i j ν M d B D) (hc : 0 < c) (hd : 0 < d) (hA : 410 ≤ A)
    (h₁ : 58 ≤ (A-4)*c) (h₂ : 51+2*|B| ≤ (A-4)*d)
    (hC : 1 ≤ C) (hD : 1 ≤ D) (hr : 3*C ≤ r) (hr' : 2*D ≤ r)
    (hP : (Fintype.card P.Index:ℝ) ≤ (r:ℝ)^(2*A+6))
    (hk : A+4 ≤ K) (hk' : (A+2)*|B| ≤ K) : Higher i j ν P K := by
  have ho := M.scales.r_pos
  have hrank := P.rank_root hP
  constructor
  · intro E
    have h := hl.ordinary 2 (.inl rfl) 0
    rw [show (((2:ℕ):ℝ)-1)/2+c = 1/2+c by push_cast; ring] at h
    exact (P.correction_slot le_rfl E _ h).mono (M.top_price hc hA hC hr)
  · intro E
    have h := hl.ordinary 3 (.inr rfl)
    rw [show (((3:ℕ):ℝ)-1)/2+c = 1+c by push_cast; ring] at h
    have ht := P.correction_rank Subset.rfl M.covers (by decide : 2 ≤ 3) E h
    rw [Nat.cast_ofNat] at ht
    exact ht.trans (M.third_price hc h₁ hr hrank (Real.sqrt_nonneg _))
  · intro E n hn hn' T hT
    refine (P.correction_rank M.whole_range (M.covers_all T) hn E
      (hl.full n (by omega))).trans ?_
    have hf : (n:ℝ)*C ≤ (r:ℝ)^(1:ℝ) := by
      rw [Real.rpow_one]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hn' : (n:ℝ) ≤ 3)
        (zero_le_one.trans hC)).trans hr
    rw [← mul_assoc]
    refine exp_mul ho hf hrank (Real.sqrt_nonneg _) ?_
    linarith [le_mul_of_one_le_right (by linarith : 0 ≤ K) (cast_one (card_pos.mpr hT))]
  · intro E n hn hn' T
    obtain ⟨F, he, hu⟩ := hh n hn T
    exact (P.correction_high M.whole_range (M.covers_all T) (by omega) E he hu).trans
      ((M.high_price hd h₂ hD hr' hn hn' _).trans (exp_mono ho
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right hk' (Nat.cast_nonneg _)))))

theorem higher (h : Setting β ν i j) :
    ∃ A₀ ≥ (10:ℝ), ∃ η₁ > (0:ℝ), ∀ A ≥ A₀, ∀ ε : ℝ, (A+2)*ε ≤ 1/3 →
      ∀ η : ℝ, 0 < η → η ≤ η₁ → ∀ C₀ : ℝ, ∀ b ≥ (1:ℝ), ∃ K : ℝ,
      Along i j ν η C₀ fun R r => ∀ {p : ℤ} {k : ℕ} {M : Mesh A R r p ε}
        (P : Basis M k b), Higher i j ν P K := by
  obtain ⟨c, hc, η₀, hη₀, hl⟩ := low_input h
  obtain ⟨d, hd, B, η₁, hη₁, hh⟩ := high_input h
  let A₀ := max 410 (max (4+58/c) (4+(51+2*|B|)/d))
  refine ⟨A₀, le_max_of_le_left (by norm_num), min η₀ η₁, lt_min hη₀ hη₁,
    fun A hA ε he η hη hη' C₀ b hb => ?_⟩
  obtain ⟨C, hC, hs⟩ := hl η hη (hη'.trans (min_le_left _ _)) C₀
  obtain ⟨D, hD, ht⟩ := hh η hη (hη'.trans (min_le_right _ _)) C₀
  have ha := le_of_max_le_right hA
  have h₁ : 58 ≤ (A-4)*c := (div_le_iff₀ hc).mp (by linarith [le_of_max_le_left ha])
  have h₂ : 51+2*|B| ≤ (A-4)*d := (div_le_iff₀ hd).mp (by linarith [le_of_max_le_right ha])
  have hr : ∀ᶠ r : ℕ in atTop, max (3*C) (2*D) ≤ r :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  refine ⟨max (A+4) ((A+2)*|B|), (((Along.radius hs).both (Along.radius ht)).both
    (Along.order (hr.and (Basis.rank hb)))).mono ?_⟩
  rintro R r ⟨⟨hL, hH⟩, hr, hP⟩ p k M P
  exact P.higher (hL M) (hH M) hc hd (le_of_max_le_left hA) h₁ h₂ hC hD
    (le_of_max_le_left hr) (le_of_max_le_right hr) (hP P he) (le_max_left _ _) (le_max_right _ _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
