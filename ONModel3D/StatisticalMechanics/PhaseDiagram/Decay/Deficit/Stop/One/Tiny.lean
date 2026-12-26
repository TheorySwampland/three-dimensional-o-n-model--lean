module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Remainder

/-! The mixed remainder is uniformly negligible at any prescribed tolerance, simultaneously
on every mark and every slab of the prescribed radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One

open MeasureTheory Finset Filter Ladder Endpoint
open Report (Record)
open Ladder.Insert (Scale)
open Joint (Mark)

variable {A y δ σ s w : ℝ} {J L K R m : ℕ}

theorem mixed_limit (R J : ℕ) (D δ y : ℝ) (hσ : 0 < σ) :
    ∀ᶠ m : ℕ in atTop, ∀ U : Mark R, √(Slice.total R J y) *
      (D * √(1/(m:ℝ)) * (2 * ((((2*R+1)^3:ℕ):ℝ) + 2))) ≤ σ * U.size^δ := by
  rw [eventually_all]
  intro U
  have hU := U.size_pos
  have h := ((((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).sqrt).const_mul D).mul_const
    (2 * ((((2*R+1)^3:ℕ):ℝ) + 2))).const_mul (√(Slice.total R J y))
  simp only [Real.sqrt_zero,mul_zero,zero_mul] at h
  exact h.eventually_le_const (by positivity)

/-- A threshold checked after the radius of the box has been fixed. -/
def Tiny (J L R m : ℕ) (A y δ σ : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ} {T : Walk μ K} {S : Low.Stop T}
    {s w : ℝ} (B : Column S ↥(slab s w R)) (hA : 0 ≤ A) (hL : 1 ≤ L) (hy : 0 < y)
    (U : Mark R), K = Fintype.card ↥(slab s w R) * m →
    (∀ x ω, |B.Q x ω| ≤ 1) → (∀ k ξ, B.γ k ξ ^ 2 ≤ 1/m) →
    (∀ ξ, ∑ k, S.shiftSize B.v k ξ ^ 2 ≤ 2) →
    Charge B.site m J (Slice.slabScale s w R hA hL hy) (U.label s w) S.time B.mixed
      (fun _ => σ * U.size^δ)

theorem eventually_tiny (J L R : ℕ) (A y δ : ℝ) (hσ : 0 < σ) :
    ∀ᶠ m : ℕ in atTop, Tiny J L R m A y δ σ := by
  obtain ⟨D,hD,h⟩ := mixed_price J
  filter_upwards [mixed_limit R J D δ y hσ,eventually_ge_atTop 1]
    with m hl hm Ω _ μ K T S s w B hA hL hy U hK hQ hγ he
  let g := √(1/(m:ℝ))
  have hg : 0 ≤ g := Real.sqrt_nonneg _
  have h₁ : g ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by
    rw [one_pow]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm) |>.trans_eq one_div_one⟩
  have hr (k : Fin K) (ξ : Record K) (ω : Ω) : |T.raw k ξ ω| ≤ g := by
    rw [B.raw,abs_mul,abs_of_nonneg (B.gain k ξ)]
    exact (mul_le_of_le_one_right (B.gain _ _) (hQ _ _)).trans (Real.le_sqrt_of_sq_le (hγ _ _))
  have h₂ : (K:ℝ) * g^2 ≤ (((2*R+1)^3:ℕ):ℝ) := by
    rw [hK,Nat.cast_mul,mul_assoc,show g^2 = 1/(m:ℝ) from Real.sq_sqrt (by positivity),
      mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0),mul_one]
    exact Nat.cast_le.mpr Slice.site_count
  refine (h B (m := m) (Slice.slabScale s w R hA hL hy) (U.label s w) hQ hr hg h₁).congr
    (fun _ _ _ => rfl) (fun ξ => ?_)
  refine le_trans ?_ (hl U)
  exact mul_le_mul (Real.sqrt_le_sqrt (Slice.total_le A L R _ hy))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add h₂ (he ξ)) zero_le_two)
      (mul_nonneg hD hg)) (by positivity) (Real.sqrt_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
