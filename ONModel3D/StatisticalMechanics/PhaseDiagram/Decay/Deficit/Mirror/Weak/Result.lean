module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.End.Charge

/-! The two-dimensional estimate in deficit-mirror.md, L11, at the original component quantifiers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak

open Finset MeasureTheory
open Price renaming coarse → cutTo
open Cumulant.Count (kernel)
open Table.Partition (Within)
open Box (ends shifted)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {C Y ε b : ℝ} {W R g l k K : ℕ}

theorem estimate {β : ℝ} (h : Setting β ν i j) : WeakEstimate i j ν := by
  refine ⟨baseExponent,by norm_num [baseExponent],10^9,by decide,10^9,by decide,
    slack,slack_pos,slack,slack_pos,by norm_num [slack],6,by norm_num,1/10^6,by norm_num,
    1/10^4,by norm_num,?_⟩
  intro K _ ε he _ k _ b η hη hη' C₀
  have hρ : 1+η ≤ 1.0001 := by linarith
  obtain ⟨H,hH,hcount⟩ := counting
  obtain ⟨n₀,C,hC,_,hi⟩ := Block.record_input h (by linarith) hρ C₀
  obtain ⟨n₁,hm⟩ := record h (by linarith) hρ C₀
  obtain ⟨N₀,h₀⟩ := threshold (max n₀ n₁)
  obtain ⟨N₁,h₁⟩ := slice_bound (i := i) (j := j) (ν := ν) K b
  refine ⟨fixed H C b,fixed_one _ _ _,max N₀ N₁,1,?_⟩
  intro R hR hr g W hRW hs B f n hn A hA r D hD hE
  have hw : 0 < (W:ℝ) := by exact_mod_cast hs.w_one
  have h₀' := (Nat.mul_le_mul_right W (le_max_left N₀ N₁)).trans hRW
  have h₁' := (Nat.mul_le_mul_right W (le_max_right N₀ N₁)).trans hRW
  obtain ⟨ha,hb,l,hl,hl'⟩ := h₀ (R/W) ((le_div_iff₀ hw).mpr (by exact_mod_cast h₀'))
  have hd : 2 * #D ≤ l := by
    have hu := ((Nat.cast_le.mpr (Rough.card_tag D)).trans hn)
    exact_mod_cast ((mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)).trans hl'.lower)

  have hl₀ := hl'.base
  have hl₄ : l ≤ l^4 := le_self_pow₀ (by omega) (by decide)
  have hI := hi (l^4) (((le_max_left _ _).trans hl).trans hl₄) R hR hr W hs.w_one hs.le g
    (hl'.gap hs hl₄)
  have hM : Marked i j ν l W R g (double i j ν R * (R/W:ℝ)^(1+η)) :=
    hm l ((le_max_right _ _).trans hl) R hR hr g W hs hl'
  have hc := zero_le_one.trans hA.shift.one_le
  have hy := Test.charge_nonneg i j ν R (l^4) W C
    (double i j ν R * (R/W:ℝ)^(1+η)) hc slack ε #D
  exact pay hs.ratio (fixed_one _ _ _) hy
    (charge_rate hs hl' hd ((Growth.profile h.state h.ne).double_pos R) hη.le ε hc H C)
    (crowded hA hs ha hb hE (by omega : 1 ≤ l) (by omega) hcount hy
      (fun ξ _ => h₁ ξ h₁' hs hA he.le hD hl' hI hM hd)) _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak
end
