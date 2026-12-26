module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Slice.Tested

/-! Small deterministic costs at fixed geometry. The number of reports is chosen after the
slab radius and before the width of the transverse window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Slice

open MeasureTheory Finset Filter Endpoint
open Ladder (Walk)
open Joint (Mark)

variable {V : Type} [Fintype V] {A y d δ ε s w : ℝ} {J L R : ℕ}

def total (R J : ℕ) (y : ℝ) : ℝ :=
  ∑ r : Fin (J+1), (((2*R+1)^3:ℕ):ℝ)^r.val * (1 / (r.val.factorial * y^(2*r.val)))

theorem total_nonneg (R J : ℕ) (hy : 0 < y) : 0 ≤ total R J y :=
  sum_nonneg fun _ _ => by positivity

theorem total_le (A : ℝ) (L R : ℕ) (H : ↥(slab s w R) → ℕ) (hy : 0 < y) :
    totalSquare J A L R H y ≤ total R J y := by
  unfold totalSquare total
  refine sum_le_sum fun r _ => ?_
  have h₁ (x : Fin r.val → ↥(slab s w R)) : square A L R H y x ≤
      1 / (r.val.factorial * y ^ (2*r.val)) :=
    div_le_div_of_nonneg_right Shape.weight_le_one (by positivity)
  refine (sum_le_sum fun x _ => h₁ x).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr site_count) _) (by positivity)

/-- Uniform single reading constant through one order above the top. -/
def Small (R J L m : ℕ) (d y δ ε : ℝ) : Prop :=
  ∃ C, (∀ {Ω X : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ} (T : Walk μ K)
      {Q : X → Ω → ℝ} {F : Ω → ℝ} (k : ℕ) (ξ : Report.Record K), Walk.Tame μ F →
      (∀ ω, |F ω| ≤ 1) → (∀ x, Walk.Tame μ (Q x)) → (∀ x ω, |Q x ω| ≤ 1) →
      T.mass k ξ ≠ 0 → ∀ a : Walk.Entry X, a.1 ≤ J+1 → |T.single Q F k ξ a| ≤ C) ∧
    ∀ U : Mark R, ((∑ r ∈ Icc L J, (r:ℝ)^d) + 1) *
      (total R J y * (18 * (1 / (m:ℝ)) * C ^ 2)) ≤ ε * U.size^(2*δ)

theorem eventually_small (R J L : ℕ) (d y δ : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, Small R J L m d y δ ε := by
  obtain ⟨C,_,hc⟩ := Walk.single_uniform (le_refl (1:ℝ)) (J+1)
  have h₁ : ∀ᶠ m : ℕ in atTop, ∀ U : Mark R,
      ((∑ r ∈ Icc L J, (r:ℝ)^d) + 1) * (total R J y * (18 * (1 / (m:ℝ)) * C ^ 2)) ≤
        ε * U.size^(2*δ) := by
    rw [eventually_all]
    intro U
    have hu := U.size_pos
    have h := (((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 18).mul_const
      (C^2)).const_mul (total R J y) |>.const_mul ((∑ r ∈ Icc L J, (r:ℝ)^d) + 1)
    simp only [mul_zero,zero_mul] at h
    exact h.eventually_le_const (by positivity)
  exact h₁.mono fun m hm => ⟨C,hc,hm⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Slice
end
