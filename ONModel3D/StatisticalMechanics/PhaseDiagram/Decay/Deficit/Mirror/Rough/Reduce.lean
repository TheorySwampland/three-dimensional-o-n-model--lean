module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Rough.Absorb

/-! Reduction to components with fewer than one exceptional label per thousand, in the small cell exponent regime. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Rough

open Finset

variable {B f n g W R k K : ℕ} {ε b s : ℝ} {A : Layout B f} {D : Finset (Tag f n)}

open MeasureTheory
variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {M : ℕ} {C η : ℝ}

/-- The remaining range of the coefficient bound after the absolute estimate. -/
def Sparse (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (κ s C δ : ℝ) (K : ℕ) (η₁ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ s → ∃ k : ℕ, ∀ b : ℝ, ∀ η : ℝ, 0 < η → η ≤ η₁ →
    ∀ C₀ : ℝ, ∃ P ≥ (1:ℝ), ∃ N₀ : ℕ, Late i j ν η C₀ fun R =>
      ∀ g W : ℕ, N₀ * W ≤ R → Scales g W R s →
        ∀ B f n : ℕ, ((f+n : ℕ) : ℝ) ≤ (R/W:ℝ)^κ → ∀ A : Layout B f, A.Good g W R k K ε b →
          ∀ r : Fin n → Fin B, ∀ D : Finset (Tag f n), 1000 * #(D ∩ A.except n) < #D →
            |A.block i j ν R K r D| ≤ allowance C δ (R/W)
              (P * (R/W:ℝ)^(C*(ε+η))) ((R/W:ℝ)^C) #D #(D ∩ A.except n)

theorem component_of_sparse {β κ δ η₁ : ℝ} (h : Setting β ν i j)
    (hκ : 0 < κ) (hs : 0 < s) (hs₁ : s ≤ 1) (hδ : 0 < δ) (hη₁ : 0 < η₁)
    (hsp : Sparse i j ν κ s C δ K η₁) : ComponentEstimate i j ν := by
  let C' := max C (max 8000000 (8000 / s))
  have hC : C ≤ C' := le_max_left _ _
  have hC₁ : 8000000 ≤ C' := (le_max_left _ _).trans (le_max_right _ _)
  have hCs : 8000 ≤ C' * s :=
    (div_le_iff₀ hs).1 ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨min κ s, lt_min hκ hs, s, hs, C', by linarith, min δ 1,
    lt_min hδ zero_lt_one, K, min η₁ 0.0001, lt_min hη₁ (by norm_num), fun ε he he' => ?_⟩
  obtain ⟨k,hk⟩ := hsp (min ε s) (lt_min he hs) (min_le_right _ _)
  refine ⟨k,fun b η hη hη' C₀ => ?_⟩
  obtain ⟨P,hP,N₀,R₀,hR⟩ := hk b η hη (hη'.trans (min_le_left _ _)) C₀
  have hη₀ := hη'.trans (min_le_right _ _)
  obtain ⟨Q,hQ,hR'⟩ := record h hη hη₀ b C₀
  refine ⟨max P Q,hP.trans (le_max_left _ _),max 1 N₀,R₀,
    fun R hR₀ hr g W hg hW hw hgap B f n hm A hA r D _ => ?_⟩
  have hwr : W ≤ R := by simpa using (Nat.mul_le_mul_right W (le_max_left 1 N₀)).trans hw
  have hsc : Scales g W R s := ⟨hg,hW,hwr,hs.le,hs₁,hgap⟩
  have hX := hsc.ratio
  by_cases hc : s ≤ ε ∨ #D ≤ 1000 * #(D ∩ A.except n)
  · have hm' := hm.trans (Real.rpow_le_rpow_of_exponent_le hX (min_le_right _ _))
    refine (hR' R hr g W s hsc k K ε he.le B f n hm' A hA r D).trans
      ((absorb hX hs₁ he.le he' hη.le (by linarith) (le_min hδ.le zero_le_one)
        (min_le_right _ _) hC₁ hCs hQ hc).trans ?_)
    exact allowance_mono hX le_rfl le_rfl hQ (le_max_right _ _) (by positivity) _ _
  · push Not at hc
    rw [min_eq_left hc.1.le] at hR
    have hw₀ := (Nat.mul_le_mul_right W (le_max_right 1 N₀)).trans hw
    have hm' := hm.trans (Real.rpow_le_rpow_of_exponent_le hX (min_le_left _ _))
    exact (hR R hR₀ hr g W hw₀ hsc B f n hm' A hA r D hc.2).trans
      (allowance_mono hX hC (min_le_left _ _) hP (le_max_left _ _) (by positivity) _ _)

theorem mirror_moment_of_sparse {β κ δ η₁ : ℝ} (h : Setting β ν i j)
    (hκ : 0 < κ) (hs : 0 < s) (hs₁ : s ≤ 1) (hδ : 0 < δ) (hη₁ : 0 < η₁)
    (hsp : Sparse i j ν κ s C δ K η₁) : MirrorMoment i j ν :=
  mirror_moment_of_component h (component_of_sparse h hκ hs hs₁ hδ hη₁ hsp)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Rough
end
