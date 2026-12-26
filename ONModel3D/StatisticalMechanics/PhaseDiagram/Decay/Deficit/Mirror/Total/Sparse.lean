module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Total.Block

/-! Choice of exponents and record thresholds. The common allowance also covers components with a macroscopic exceptional set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Total

open Finset

open MeasureTheory Position Sampling
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {B f n g W R k K : ℕ} {A : Layout B f} {ε b : ℝ} {r : Fin n → Fin B}
  {D : Finset (Tag f n)} {ξ : Tag f n → Site}
  {F : Finset (Fin f)} {S : Finset (Fin n)} {c : Fin 3}
  {l d J o m u q : ℕ} {s η P C L X Y : ℝ}

open Short
variable {β τ δ κ Q U V C' δ' : ℝ} {q' t : ℕ}

theorem of_weak (h : Setting β ν i j) (hw : WeakEstimate i j ν) : MirrorMoment i j ν := by
  obtain ⟨τ,hτ,q,hq,q',_,κ,hκ,s₀,hs₀,hs₁,C₀,_,δ,hδ,η₀,hη₀,hweak⟩ := hw
  let s := min s₀ 0.0001
  have hs : 0 < s := lt_min hs₀ (by norm_num)
  have hs' : s ≤ 0.0001 := min_le_right _ _
  have hs'' : s ≤ 1 := (min_le_left _ _).trans hs₁
  let v := max q' (100*q)
  let C := max C₀ (16000 + 8000*(v:ℝ))
  have hC₀ : 16000 + 8000*(v:ℝ) ≤ C := le_max_right _ _
  have hC : 16000 ≤ C := by linarith [Nat.cast_nonneg (α := ℝ) v]
  have hC' : 8000*(v:ℝ)+1 ≤ C := by linarith
  have hd := lt_min hδ zero_lt_one
  obtain ⟨o,ho,h₁⟩ := order hτ q
  let K := 2*o
  have hK : 0 < K := by unfold K; omega
  refine Rough.mirror_moment_of_sparse (C := C) (K := K) h (lt_min hκ hs) hs hs'' hd
    (lt_min hη₀ (by norm_num : (0:ℝ) < 0.0001)) ?_
  intro ε he he₀
  have he' := he₀.trans hs''
  obtain ⟨k,hk,h₂⟩ := order he q
  refine ⟨k,fun b η hη hη' L => ?_⟩
  have hη₁ := hη'.trans (min_le_right _ _)
  have hks : 1 ≤ k := by omega
  have ho₁ : 1 ≤ o := by omega
  obtain ⟨P,hP,hgl⟩ := Estimate.fixed_record h hs hη hη₁ he.le ho₁ (show 2*o ≤ K from le_rfl) hks b L
  obtain ⟨U,hU,hlc⟩ := Estimate.fixed_record h he hη hη₁ he.le ho₁ (show 2*o ≤ K from le_rfl) hks b L
  obtain ⟨V,hV,hr⟩ := Rough.record h hη hη₁ b L
  obtain ⟨Y,hY,N₁,R₀,hcrowd⟩ := hweak K hK ε he (he₀.trans (min_le_left _ _)) k hks
    b η hη (hη'.trans (min_le_left _ _)) L
  obtain ⟨N₂,hN⟩ := threshold hτ he K b
  let Q := max (max V Y) (max (392*P) (10000*U))
  have hVQ : V ≤ Q := (le_max_left _ _).trans (le_max_left _ _)
  have hYQ : Y ≤ Q := (le_max_right _ _).trans (le_max_left _ _)
  have hPQ : 392*P ≤ Q := (le_max_left _ _).trans (le_max_right _ _)
  have hUQ : 10000*U ≤ Q := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨2*Q,by linarith,max N₁ N₂,R₀,?_⟩
  intro R hR hrec g W hRW hsc B f n hm A hA r D ht
  have hX := hsc.ratio
  have hm' := hm.trans (Real.rpow_le_rpow_of_exponent_le hX (min_le_right _ _))
  have heη := add_nonneg he.le hη.le
  by_cases hv : #D ≤ v*#(D ∩ A.except n)
  · have habs := hr R hrec g W s hsc k K ε he.le B f n hm' A hA r D
    exact habs.trans ((rough hX hV hs'' he.le he' hη.le (by linarith) hd.le
      (min_le_right _ _) hC' hv).trans
      (mono hX le_rfl le_rfl hV (by linarith) heη _ _))
  · have ht₁ := lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (show 100*q ≤ v from le_max_right _ _)) (lt_of_not_ge hv)
    have ht₂ := lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (show q' ≤ v from le_max_left _ _)) (lt_of_not_ge hv)
    have hRW₁ := (Nat.mul_le_mul_right W (le_max_left N₁ N₂)).trans hRW
    have hRW₂ := (Nat.mul_le_mul_right W (le_max_right N₁ N₂)).trans hRW
    refine block h hsc hs' he.le he' hη.le (by linarith) ho hK hq h₁ h₂ hP hU hPQ hUQ
      hC hd.le (min_le_right _ _) (hgl R hrec) (hlc R hrec) (hN _ (ratio hsc hRW₂))
      hA hm' ht ht₁ ?_
    intro hbig
    have hsc' := enlarge hsc (min_le_left _ _) hs₁
    have hm'' := hm.trans (Real.rpow_le_rpow_of_exponent_le hX (min_le_left _ _))
    exact (hcrowd R hR hrec g W hRW₁ hsc' B f n hm'' A hA r D hbig ht₂).trans
      (mono hX (le_max_left _ _) (min_le_left _ _) hY hYQ heη _ _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Total
end
