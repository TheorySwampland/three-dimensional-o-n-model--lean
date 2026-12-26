module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Interface.Mirror

/-! Monotonicity of the cancellation order in the mirror moment estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit

open Finset

open MeasureTheory

variable {k k' : ℕ} {b : ℝ}

/-- Shortening the list of vanishing moments keeps a high kernel admissible. -/
theorem High.lower {o : Site} {d : ℕ} {H : Site → Site → ℝ}
    (h : High o d k b H) (hk : k' ≤ k) : High o d k' b H :=
  ⟨h.toLocal, fun x e he => h.kill x e fun c => (he c).trans_le hk⟩

/-- A low kernel keeps all the polynomials in any smaller list. -/
theorem Low.lower {o : Site} {d : ℕ} {H : Site → Site → ℝ}
    (h : Low o d k b H) (hk : k' ≤ k) : Low o d k' b H :=
  ⟨h.side, h.support, h.bound, h.symmetric, h.square,
    fun x e he => h.keep x e fun c => (he c).trans_le hk⟩

theorem Layers.lower {p : ℤ} {g W R B : ℕ} {ε : ℝ} {o : Fin B → Site}
    {S : Fin B → Finset Site} {w d : Fin B → ℕ} {E₀ : Fin B → Site → Site → ℝ}
    (h : Layers p g W R k ε b o S w d E₀) (hk : k' ≤ k) :
    Layers p g W R k' ε b o S w d E₀ :=
  ⟨h.depth, h.apart, h.range, h.full, h.side_le, h.side_small, h.side_ge,
    fun l => (h.low l).imp_left fun hl => hl.lower hk⟩

variable {N : ℕ+}

/-- The mirror moment estimate for every sufficiently large cancellation order. -/
def MirrorMoment' (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∃ κ > (0:ℝ), ∃ s > (0:ℝ), ∃ C ≥ (1:ℝ), ∃ K : ℕ, ∃ η₁ > (0:ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ b : ℝ,
    ∀ η : ℝ, 0 < η → η ≤ η₁ → ∀ C₀ : ℝ, ∃ C₁ ≥ (1:ℝ), ∃ N₀ : ℕ, Late i j ν η C₀ fun R =>
      ∀ g W : ℕ, 1 ≤ g → 1 ≤ W → N₀ * W ≤ R → (W:ℝ) * (R/W:ℝ)^(-s) ≤ g →
        ∀ (p : ℤ) (B : ℕ) (o : Fin B → Site) (S : Fin B → Finset Site) (w d : Fin B → ℕ)
          (E₀ : Fin B → Site → Site → ℝ) (a : ℤ → ℝ), Layers p g W R k ε b o S w d E₀ → Shift K b a →
          ∀ (f n : ℕ), ((f + n : ℕ) : ℝ) ≤ (R/W:ℝ)^κ → ∀ (T : Finset (Fin f)) (l : Fin f → Fin B)
            (c : Fin f → ℕ) (u : Fin f → Site) (S' : Fin f → Finset Site) (H : Fin f → Site → Site → ℝ),
            (∀ e ∉ T, High (u e) (c e) k b (H e) ∧ c e ≤ d (l e) ∧ S' e ⊆ S (l e) ∧
              ∀ x ∈ S' e, cell (u e) (c e) x ⊆ S' e) →
            (∀ e ∈ T, Local (u e) (c e) b (H e) ∧ (c e : ℝ) ≤ b * W ∧ S' e ⊆ front₀ p g R R ∧
              ∀ x ∈ S' e, cell (u e) (c e) x ⊆ S' e) →
              |∫ σ, (∑ y ∈ Fintype.piFinset S', rows u c H (fun x => appellAt i j ν R x σ) y *
                  rows u c H (fun x => appellAt i j ν R x (flip p σ)) y) *
                    overlap i j ν R K p S w E₀ a σ ^ n ∂ν.toMeasure| ≤
                C₁ ^ (f+n) * ((f+n : ℕ) : ℝ) ^ (((f+n : ℕ) : ℝ)/2) *
                  (R/W:ℝ) ^ (C * ((ε+η) * (f+n) + T.card))

theorem MirrorMoment.uniform {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    (h : MirrorMoment i j ν) : MirrorMoment' i j ν := by
  obtain ⟨κ, hκ, s, hs, C, hC, K, η₁, hη₁, hf⟩ := h
  refine ⟨κ, hκ, s, hs, C, hC, K, η₁, hη₁, fun ε he he' => ?_⟩
  obtain ⟨k₀, hk⟩ := hf ε he he'
  refine ⟨k₀, fun k hkk b η hη hη' C₀ => ?_⟩
  obtain ⟨C₁, hC₁, N₀, R₀, hR⟩ := hk b η hη hη' C₀
  refine ⟨C₁, hC₁, N₀, R₀, fun R hR₀ hrec g W hg hW hw hgap p B o S w d E a hL ha
    f n hm T l c u V H ho ht => ?_⟩
  exact hR R hR₀ hrec g W hg hW hw hgap p B o S w d E a (hL.lower hkk) ha f n hm T l c u V H
    (fun e he => ⟨(ho e he).1.lower hkk, (ho e he).2⟩) ht

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit
end
