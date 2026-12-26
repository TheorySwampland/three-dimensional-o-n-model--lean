module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Finish.Fence

/-! Combine the common guard and the stable column, at the halved exponent for the cap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Finish

open MeasureTheory Finset Report Ladder
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped Classical

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {φ : RealTest} {β A κ b b₁ b₂ c c₁ τ s C δ d D γ C₁ : ℝ} {n p R K m : ℕ}
  {P : Protocol ↥(slab s (thickness n) R) K} {I : Type}
  {𝒯 : Test i j ν R (firstOrder κ n) (lastOrder A R) A P I}

theorem Interior.outcome [Fintype I] (h : Setting β ν i j) (hφ : IsWindow φ)
    (hR : 0 < R) (hκ : 0 < κ) (hδ : 0 < δ) (hδc : δ ≤ c) (hδ' : δ ≤ 1/16)
    (hA : 4 + 402/(δ/2) ≤ A) (hr : Room N A κ b b₁ b₂ c c₁ p n)
    (hJ : firstOrder κ n ≤ lastOrder A R)
    (hs : Seed i j ν s (thickness n) A c R (firstOrder κ n) (lastOrder A R)
      (tiny κ b₂ n) (tiny κ b n))
    (ht : Cover 𝒯 d (tiny κ b₁ n)) (hp : Pieces 𝒯 D (tiny κ b n) (fee n))
    (hg : ∀ k ξ, P.gain k ξ ≤ 1/4)
    {hq : Signal (signal i j (slab s (thickness n) R))}
    (hu : Interior 𝒯 hq m p b c δ D C τ) :
    Outcome i j ν φ s n p R m P c₁ (16 * n^2 * C) τ := by
  have hn : 1 ≤ n := le_trans (by decide : 1 ≤ 4) hr.four
  have hN : 2 ≤ N.val := by have := h.lower; omega
  have hv := pair_pos κ hn
  have hv1 := pair_le hκ hn
  have hvr := fun (r : ℕ) (hl : firstOrder κ n ≤ r) (_ : r ≤ lastOrder A R) => hr.floor r hl
  obtain ⟨g,hg',hb,hcost,hw⟩ := hs.opening ht h hφ hR (Nat.cast_pos.mpr hn) hr.pay hq hδ hδc hδ'
    (thickness_pos hn).le hv hr.ratio hvr m
  obtain ⟨inner,hi,hl,hc⟩ := hu g hg' hcost hw
  let hreg := hq.regular ν.toMeasure
  have h₁ := keep_total_add hg' hreg
  have hπ : 7/8 ≤ P.total (signal i j _) ν.toMeasure (g K) := by linarith [hr.prior]
  have hu' := guard hi (known_fence 𝒯 hg' hreg D (pairRadius κ n)) hg hπ (reserve_pos κ b n)
  obtain ⟨⟨ι,hi',W,ε,hε,hprice,hreach,himp⟩,hcol⟩ := hc hu'
  have hstop := joint_fence hp hN h.ne hR (half_pos hδ) (by linarith) hA hr.low hr.first hg' hreg hcost
    hvr hv1 hi hl hu' W hreach hε himp
  exact Joint.outcome hN h.ne hφ hR hκ hr hJ hg' hreg hb hcost hu'
    (hstop.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hprice zero_le_two))) hcol

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Finish
end
