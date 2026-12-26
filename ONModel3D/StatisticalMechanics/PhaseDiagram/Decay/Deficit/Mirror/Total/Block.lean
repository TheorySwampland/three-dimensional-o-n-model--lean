module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Total.Time

/-! Combining the short, strongly isolated and weakly isolated estimates on one connected component. -/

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

theorem ordinary (h : 1000*#(D ∩ A.except n) < #D) (hm : #D ≤ 2) :
    ∀ a ∈ D, a ∉ A.except n := by
  intro a ha he
  have : 0 < #(D ∩ A.except n) := card_pos.2 ⟨a,mem_inter.2 ⟨ha,he⟩⟩
  omega

theorem block (h : Setting β ν i j)
    (hs : Rough.Scales g W R s) (hs₀ : s ≤ 0.0001)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (ho : 4 ≤ o) (hK : 0 < K) (hq : 8 ≤ q)
    (h₁ : 800*(q:ℝ) ≤ τ*o) (h₂ : 800*(q:ℝ) ≤ ε*k)
    (hP : 1 ≤ P) (hU : 1 ≤ U) (hQ : 392*P ≤ Q) (hQ' : 10000*U ≤ Q)
    (hC : 16000 ≤ C) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hgl : Universal i j ν R k K o P b s ε η)
    (hlc : Universal i j ν R k K o U b ε ε η)
    (hx : Room K b τ ε (R/W:ℝ)) (hA : A.Good g W R k K ε b)
    (hm : ((f+n:ℕ):ℝ) ≤ (R/W:ℝ)^s)
    (ht : 1000*#(D ∩ A.except n) < #D) (ht' : 100*q*#(D ∩ A.except n) < #D)
    (hw : 2 < #D → |A.crowded i j ν R K W r D τ q| ≤
      bound C δ (R/W:ℝ) Q ε η #D #(D ∩ A.except n)) :
    |A.block i j ν R K r D| ≤ bound C δ (R/W:ℝ) (2*Q) ε η #D #(D ∩ A.except n) := by
  have hQ₁ : 1 ≤ Q := by linarith
  have heη := add_nonneg he hη
  have hx₀ := hs.ratio
  have hn : 0 < #D := by omega
  rcases le_or_gt #D 2 with hsmall | hbig
  · have hk : 200 ≤ ε*k := by
      have hq' : (8:ℝ) ≤ q := by exact_mod_cast hq
      linarith
    have hc := control h hs hs₀ he he' hη hη' ho hK hk hP hU hQ hQ' hgl hlc
      hx.depth hx.pair hx.fine hA n
    exact (hc.result r hn hsmall (ordinary ht hsmall)).trans
      ((short hx₀ hC hQ₁ heη hsmall δ _).trans
        (mono hx₀ le_rfl le_rfl hQ₁ (by linarith) heη _ _))
  · have hm' : (#D:ℝ) ≤ 2*(R/W:ℝ)^s :=
      ((Nat.cast_le.2 (Rough.card_tag D)).trans hm).trans
        (le_mul_of_one_le_left (by positivity) (by norm_num))
    have hg := hgl g W hs hx.fine B f n A hA r D hm'
    have hh := (Strong.sparse hg hs₀ he' hη' ht' hx.coarse h₁ h₂).trans
      (tiny hx₀ (by linarith : 0 ≤ C) hd hd' hP hQ heη _ #(D ∩ A.except n))
    rw [Layout.cases_eq A i j ν R K W r D τ q]
    exact (abs_add_le _ _).trans ((add_le_add (hw hbig) hh).trans
      (twice hx₀ hQ₁ hn _ _ _ _ _))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Total
end
