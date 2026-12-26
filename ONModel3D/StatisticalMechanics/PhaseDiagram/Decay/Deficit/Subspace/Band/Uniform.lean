module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Band.Balance
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Matrix.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Mirror.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Length.Fine

/-! Common constants for both estimates of the unconditional mixed vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open MeasureTheory Filter Finset

variable {N : ℕ+} {i j : Fin N} {β A ε b : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {R r k : ℕ} {p : ℤ} {M : Mesh A R r p ε}

/-- An estimate summable over all dyadic increments, without a cutoff. -/
def Frequencies (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (P : Basis M k b) (C δ : ℝ) : Prop :=
  ∀ f ≤ 2*r, ∀ (T : Finset (Fin f)) (l : Fin f → Fin M.B) (D : Band M k b T l), ∀ a ≤ 2*r,
    energyNorm ν.toMeasure (draw ν p) (P.reading (signalAt i j ν R)) (D.table i j ν) a ≤
      (r:ℝ)^score r a f (C * T.card) 0.0002 * D.volume^δ

theorem frequencies (h : Setting β ν i j) (hm : MirrorMoment i j ν)
    (hf : FineCoarse i j ν) (hz : FineZero i j ν) :
    ∃ A₀ ≥ (10:ℝ), ∃ C ≥ (1:ℝ), ∃ K : ℕ, ∃ η₁ > (0:ℝ),
      ∀ A ≥ A₀, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → (A+2)*ε ≤ 1/3 → ∃ k₀ : ℕ, ∀ k ≥ k₀,
      ∀ b ≥ (1:ℝ), ∀ a : ℤ → ℝ, Shift K b a →
      ∀ η : ℝ, 0 < η → η ≤ η₁ → extra A C * (ε+η) ≤ 0.01 → ∀ C₀ : ℝ, ∃ δ > (0:ℝ),
        Along i j ν η C₀ fun R r => ∀ {p : ℤ} {M : Mesh A R r p ε} (P : Basis M k b),
          Frequencies i j ν P (extra A C) δ := by
  obtain ⟨A₀, hA₀, C, hC, K, η₁, hη₁, h₁⟩ := reflection hm
  obtain ⟨c, hc, k₁, η₂, hη₂, h₂⟩ := control hf hz
  refine ⟨A₀, hA₀, C, hC, K, min η₁ (min η₂ (1/20)),
    lt_min hη₁ (lt_min hη₂ (by norm_num)), fun A hA ε hε hε' he => ?_⟩
  have hA₁ := hA₀.trans hA
  obtain ⟨k₂, h₃⟩ := h₁ A hA ε hε hε'
  refine ⟨max k₁ k₂, fun k hk b hb a ha η hη hη' ht C₀ => ?_⟩
  obtain ⟨hη₃, hη₄, hη₅⟩ := (show η ≤ η₁ ∧ η ≤ η₂ ∧ η ≤ 1/20 by simpa only [le_min_iff] using hη')
  obtain ⟨B, hB, hM⟩ := h₂ η hη hη₄ C₀ b k (le_of_max_le_left hk) A hA₁
  obtain ⟨F, hF, hU⟩ := directions h hη hη₅ C₀
  obtain ⟨q, hq, δ, hδ, hi⟩ := balance hc (rough_pos hA₁ hB hc)
  obtain ⟨L, hL⟩ := exists_nat_gt (max (2*A+8) (22+q))
  have hL₀ : 1 ≤ L := by
    have : (1:ℝ) ≤ L := by linarith [(le_max_left (2*A+8) (22+q)).trans hL.le]
    exact_mod_cast this
  have hR := h₃ k (le_of_max_le_right hk) b hb a ha η hη hη₃ ht C₀ L
  have hr : ∀ᶠ r : ℕ in atTop, max (1+9*b) (Band.rowCost F b) ≤ r :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  refine ⟨δ, hδ, ((((((hM.both hR).both (Along.radius hU)).both (Along.order hr)).both
    (Along.order (basis_length hF hb 4))).both
    (Along.order (basis_length hF hb (8 * (4000 * (L+1)))))).both
    (Along.order (low_band L hL₀))).mono ?_⟩
  rintro R r ⟨⟨⟨⟨⟨⟨hc₁, hm₁⟩, hd⟩, hr⟩, hu⟩, hv⟩, hl⟩ p M P f hfr T l D n hn
  refine hi M.scales.r_pos D.volume_pos D.volume_le ?_
    (D.high_band P (hc₁ M) hc hB (le_of_max_le_left hr) hfr hn (hu P he hd).1) ?_
  · have : 0 ≤ A+2 := by linarith
    have := zero_le_one.trans hC
    unfold extra
    positivity
  · intro hcut
    exact hl D h.state ha hC (hm₁ P) ((hv P he hd).2.coarse M.scales.r_pos
      (le_of_max_le_left hL.le)) (D.fine_moment hb hd hfr (le_of_max_le_right hr)
        (le_of_max_le_right hL.le) hcut) hfr n hn

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
