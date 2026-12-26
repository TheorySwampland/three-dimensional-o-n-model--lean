module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Price.Factor

/-! Moving different groups out of range can only lower the price on any prescribed side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Price

open Finset

open Module
open Cumulant.Count (Index position value_pair pair point fullEnergy fullPrice)
open Table.Position (energy rankAt linear value rankAt_integrable)

variable {ι κ : Type} [Fintype κ] {x y : ι → Site} {A : Finset ι} {t L : ℝ}
  {U : ι → List (Finset ι)}

theorem value_offset (h : Merge.Offset (3*L) x y U) (hL : 0 < L)
    (e : κ → ι) (k : Index κ) (ht : t ≤ L)
    (hk : |value (coefficients κ) (constants κ) (position (y ∘ e)) k| ≤ t) :
    value (coefficients κ) (constants κ) (position (y ∘ e)) k =
      value (coefficients κ) (constants κ) (position (x ∘ e)) k := by
  rcases k with ⟨i,j,a⟩ | ⟨b,j⟩
  · rw [coefficients, constants, value_pair] at hk
    have hs : Merge.shares U (e i) (e j) := by
      by_contra hn
      obtain ⟨n,hf,hp⟩ := face_upper a
      have he := (h.far _ _ hn n hf).trans (hp _ _)
      have he' := he.trans (mul_le_mul_of_nonneg_left (hk.trans ht) zero_le_two)
      linarith
    rw [coefficients, constants, value_pair, value_pair]
    refine congrArg _ (funext fun c => ?_)
    simp only [Pi.sub_apply,point,position,Function.comp_apply,← Int.cast_sub]
    exact congrArg Int.cast (congrFun (h.same _ _ hs).symm c)
  · simp [value,coefficients,Cumulant.Count.rows]

theorem rank_offset (h : Merge.Offset (3*L) x y U) (hL : 0 < L) (e : κ → ι) (ht : t ≤ L) :
    finrank ℝ (space (y ∘ e) t) ≤ finrank ℝ (space (x ∘ e) t) := by
  apply Submodule.finrank_mono
  refine Submodule.span_mono (Set.image_mono ?_)
  intro k hk
  exact (congrArg abs (value_offset h hL e k ht hk)).symm.trans_le hk

theorem energy_offset (h : Merge.Offset (3*L) x y U) (hL : 1 ≤ L) (e : κ → ι) :
    fullEnergy L (y ∘ e) ≤ fullEnergy L (x ∘ e) := by
  have hi (z : ι → Site) := rankAt_integrable (coefficients κ) (constants κ) (position (z ∘ e))
    le_rfl hL
  refine intervalIntegral.integral_mono_on hL (hi y) (hi x) fun t ht => ?_
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.2 (rank_offset h (zero_lt_one.trans_le hL) e ht.2)) (zero_le_one.trans ht.1)

theorem price_offset (h : Merge.Offset (3*L) x y U) (hL : 1 ≤ L) (e : κ → ι) :
    fullPrice L (y ∘ e) ≤ fullPrice L (x ∘ e) := by
  rw [fullPrice, fullPrice, Real.exp_le_exp]
  linarith [energy_offset h hL e]

theorem sides_offset [Fintype ι] [DecidableEq ι] (h : Merge.Offset (3*L) x y U) (hL : 1 ≤ L)
    (ha : ∀ i j, Merge.shares U i j → (i ∈ A ↔ j ∈ A)) :
    fullPrice L y ≤ fullPrice L (fun i : ↥A => x i) * fullPrice L (fun i : ↥(Aᶜ) => x i) := by
  refine ((closed_of_offset h (zero_lt_one.trans_le hL) ha).price_le hL).trans ?_
  exact mul_le_mul (price_offset h hL (fun i : ↥A => i))
    (price_offset h hL (fun i : ↥(Aᶜ) => i)) (Real.exp_pos _).le (Real.exp_pos _).le

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Price
end
