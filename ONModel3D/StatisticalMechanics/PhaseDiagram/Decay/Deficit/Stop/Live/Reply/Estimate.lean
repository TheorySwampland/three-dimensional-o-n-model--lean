module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Reply.Error
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Strong.Split

/-! Implementation of the common inputs for the two live reply matrices
and the third-order martingale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live.Plan

open MeasureTheory Matrix Finset Ladder Report
open Schatten (norm)
open scoped Classical

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w τ : ℝ} {K R m : ℕ}
  {T : Walk μ K} {site : Fin K → ↥(slab s w R)}
  {D : Plan T site m τ} {S : Low.Stop T} {ξ : Record K} {a b δ σ p B ε : ℝ} {z c : ℝ}

theorem error_bound {I : Mark R} {X Y : Record K → ℝ} (L : Limits p δ B a b c)
    (hσ : 0 ≤ σ) (he : 19*σ ≤ c) (hX : One S.chance.tree p δ B σ I X)
    (hY : ∀ ξ, 0 ≤ Y ξ) (h : ∀ ξ, Y ξ ≤ 17*σ*I.size^δ + 2 * X ξ) :
    One S.chance.tree p δ B c I Y := by
  have hp := zero_lt_one.trans_le L.order
  have h₁ : One S.chance.tree p δ B (17*σ) I (fun _ => 17*σ*I.size^δ) :=
    One.of_const hp L.provisional (by positivity) L.mark.le
      (fun _ => mul_nonneg (by positivity) (Real.rpow_nonneg I.size_pos.le _)) (fun _ => le_rfl)
  exact (((h₁.add L.order (hX.scale hp zero_le_two)).le hp.le hY h).mono
    (zero_le_one.trans L.provisional) (by linarith))

theorem estimate (L : Limits p δ B a b c) (hσ : 0 ≤ σ)
    (he : 19*σ ≤ c) (hz : 2*z + 2*σ ≤ b)
    (hi : ∀ ξ k, k < S.time ξ → D.inside δ a k ξ)
    (hZ : ∀ ξ, Static ((D.family S).F ξ) b)
    (hj : ∀ ξ (k : Level R), √(4 / m) * norm 2 (Low.initThree ((D.family S).F ξ)) ≤
      a/100 * level k)
    (hs : D.Small S δ σ) (hr : Replies S D.Q site m D.γ D.v p δ B z σ) :
    D.Estimate S p δ B a b c where
  toLimits := L
  inside := hi
  static := hZ
  step := hj
  first I := error_bound L hσ he (hr.first I) (fun _ => Low.errOne_nonneg _) (hs.one hσ I)
  second I := error_bound L hσ he (hr.second I) (fun _ => Low.errTwo_nonneg _) (hs.two_le hσ I)
  four I := four hr L.order L.provisional hz I

/-- The conclusion needed by the remaining tests at a given provisional constant. -/
theorem improve {A v z' C : ℝ} {L : ℕ} (hA : 0 ≤ A) (hL : 1 ≤ L) (hv : 0 < v)
    (H : D.Estimate S p δ B a b c) (hC : Uniform p C) (hroom : C*b ≤ ε*(a/100))
    (hz : √(4*τ) * (9*(a/100)) + c ≤ z') (hz' : z ≤ z')
    (hr : Replies S D.Q site m D.γ D.v p δ B z σ)
    {hp : 0 < p} (hB : ((D.scores S).tests hp δ H.pos).Bounded S.chance.tree B) :
    ((D.scores S).tests hp δ H.pos).Better S.chance.tree B ε ∧
      ∃ P : LowSplit S D.Q site m (Slice.slabScale s w R hA hL hv) p δ B a,
        P.l = 4*τ ∧ P.Charges z' :=
  ⟨H.better hB hC hroom,H.split hB hA hL hv hz (fun I => (hr.sheet I).mono H.lower hz')⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live.Plan
end
