module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Assembly.Stage

/-! Realizing all deterministic hypotheses on a single kept family of terminal tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Balance

open Filter MeasureTheory Finset Ladder Endpoint Report
open Joint (Mark Layout Warm Guard Fence Cover Closed fee reserve thickness radius pairRadius tiny)
open Joint.Control (Setup Prepared SettingAt fixed Many shrink initialCost)
open scoped Classical

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R J K m n h : ℕ} {A s τ C p δ D κ b c d a Z : ℝ} {I : Type} [Fintype I]
  {P : Protocol ↥(slab s (thickness n) R) K}
  {𝒯 : Test i j ν R (firstOrder κ n) J A P I}
  {g : ℕ → Record K → SpinConfiguration N → ℝ}
  {F : Factor A C p} {E : Setup 𝒯 g m (pairRadius κ n)}
  {f : ℕ → Record K → Prop}

local notation "r₀" => atScale κ b δ n h
local notation "g₁" => One.rate P (unit i j ν R)

variable {step : ↥(slab s (thickness n) R) × Fin m ≃ Fin K} {γ c₁ C₁ e : ℝ}
  (V : Ready F κ b c δ d D a Z n h J R m (unit i j ν R))

namespace Ready

include V

omit [Fintype I] in
theorem setup (hN : 2 ≤ N.val) (hij : i ≠ j)
    (hk : Keeping P (signal i j _) 𝒯.pass g)
    (hq : Regular (signal i j (slab s (thickness n) R)) ν.toMeasure) :
    Setup 𝒯 g m (pairRadius κ n) := by
  have hn : 1 ≤ n := by have := V.large; omega
  exact ⟨hN,hij,hk,hq,hn.trans V.geometry,Joint.thickness_le hn,V.high,V.first,V.floor,V.last,
    V.trunc,V.many,Joint.pair_pos κ hn,Joint.pair_le V.power hn⟩

omit [Fintype I] in
theorem layout (E : Setup 𝒯 g m (pairRadius κ n)) :
    ∃ ℓ, Layout E.board.Λ J ℓ δ := by
  obtain ⟨ℓ,hr⟩ := Lift.exists_rankPlan (Λ := E.board.Λ) (J := J) E.radius E.small V.height
  exact ⟨ℓ,hr,rfl,fun _ => rfl,show 3 < firstOrder κ n by have := V.first; omega,
    (by decide : 3 ≤ 10).trans (V.first.trans V.trunc),V.mark,V.small,V.rank⟩

omit [Fintype I] in
theorem horizon (step : ↥(slab s (thickness n) R) × Fin m ≃ Fin K) :
    K ≤ m^2 := by
  have hK : K = Fintype.card ↥(slab s (thickness n) R) * m := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using (Fintype.card_congr step).symm
  rw [hK,sq]
  exact Nat.mul_le_mul_right m (Slice.site_count.trans V.volume)

theorem run (E : Setup 𝒯 g m (pairRadius κ n)) (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (hF : Faces P (signal i j _) ν.toMeasure step R (unit i j ν R) τ γ c₁ C₁)
    (hT : Cover 𝒯 d e)
    (hw : Warm E.board.T E.board.Q P.site (fun x => (x.val 0).toNat)
      m J (firstOrder κ n) R A (pairRadius κ n) δ (initialCost κ c n) (Mark.label s (thickness n))) :
    ∃ H : Run r₀ E F δ D τ, H.exponent = d ∧ H.opening = initialCost κ c n := by
  obtain ⟨ℓ,hr⟩ := V.layout E
  exact ⟨⟨V.fit,V.moment,hτ,hτ',V.scale,step,⟨_,_,_,hF⟩,V.horizon step,ℓ,hr,
    d,⟨_,hT⟩,_,V.opening,hw,V.cheap,V.edge,V.mixed⟩,rfl,rfl⟩

end Ready

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Balance
end
