module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Run.Threshold

/-! Simultaneous closure of the scalar, phase and matrix thresholds by the provisional constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Balance

open MeasureTheory Finset Ladder Endpoint Report
open Joint (Mark Layout Warm Guard Fence Cover)
open Joint.Control (Setup)
open scoped Classical

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R L J K m : ℕ} {A s w τ C p δ D : ℝ} {I : Type} [Fintype I]
  {P : Protocol ↥(slab s w R) K} {𝒯 : Test i j ν R L J A P I}
  {g : ℕ → Record K → SpinConfiguration N → ℝ}
  {r : Rate} {F : Factor A C p} {E : Setup 𝒯 g m (r.y/4)}

open Joint (Threshold Closed)
open Joint.Control (fixed)

namespace Run

variable (H : Run r E F δ D τ) {S : Low.Stop E.board.T}
  {f : ℕ → Record K → Prop} {a Z q z : ℝ}

local notation "g₁" => One.rate P (unit i j ν R)
local notation "v₁" => P.keepDrift (signal i j _) (g K)

variable (G : Guard P (signal i j _) ν.toMeasure (g K) z (H.act a z f))
local notation "S₀" => G.system E.keep E.reg

theorem close_of {ι : Type} [Fintype ι] {T : Schatten.Tree (Record K)}
    {s : Record K → ℕ} {inner : ℕ → Record K → Prop} (W : Threshold ι K)
    {ε : ℝ} (he : ε < 1) (hc : W.cost ε ≤ q)
    (hr : ∀ ξ, ¬ inner (s ξ) ξ → ∃ i, W.level i ≤ W.X i ξ)
    {X : Prop} (h : ∀ b ≥ (1:ℝ), W.Bounded T b → W.Better T b ε ∧ X) :
    Closed T s inner q ∧ X := by
  have hi : W.Improves T ε := fun b hb hB => (h b hb hB).1
  have h₁ := (W.close T he hi).1
  have h₂ : W.Bounded T 1 := by
    intro i
    rw [one_pow,one_mul]
    exact (h₁ i).trans (mul_le_of_le_one_left (W.scale_pos i).le he.le)
  exact ⟨⟨ι,inferInstance,W,ε,he,hc,hr,hi⟩,(h 1 le_rfl h₂).2⟩

theorem close (hE : 2*z ≤ r.E^2) (hz : z ≤ 1) (he : r.ε < 1) (hq : 0 ≤ q)
    (hc : (H.tests S₀).cost r.ε ≤ q/4)
    (hD : H.Diagonal S₀ a z Z q f) (hF : H.Frozen S₀ q f) (hP : H.Paired Z) :
    Closed (S₀).chance.tree (S₀).time (H.gate a f) q ∧
      Joint.StableColumn S₀ (H.act a z f) E.board.Q P.site (fun x => (x.val 0).toNat)
        m J L R A r.y (τ + r.ω) := by
  obtain ⟨M,hM,hm,hdiag⟩ := hD
  obtain ⟨ι,hi,L₀,hL,hl,hf⟩ := hF
  refine close_of (M.mix ((H.tests S₀).mix L₀)) he ?_ ?_ ?_
  · rw [Threshold.cost_mix,Threshold.cost_mix]
    linarith
  · intro ξ h
    rw [Threshold.reach_mix,Threshold.reach_mix]
    by_cases hm' : E.board.inside (fixed 𝒯) a δ ((S₀).time ξ) ξ
    · by_cases hs : H.inside ((S₀).time ξ) ξ
      · exact .inr (.inr (hl ξ fun h₀ => h ⟨hm',hs,h₀⟩))
      · exact .inr (.inl (H.reach S₀ ξ hs))
    · exact .inl (hm ξ hm')
  · intro b hb hW
    rw [Threshold.bounded_mix,Threshold.bounded_mix] at hW
    obtain ⟨h₁,h₂⟩ := hdiag b hb hW.1
    have h₃ := H.prior G hE hz hb hW.2.1 h₁
    obtain ⟨h₄,h₅⟩ := hf b hb hW.2.2 (H.replies h₃)
    obtain ⟨h₆,h₇⟩ := hP (act := H.act a z f) (fun _ _ _ => G.step E.keep E.reg)
      (G.wide E.keep E.reg) h₃ h₅
    obtain ⟨h₈,h₉⟩ := h₂ h₆
    rw [Threshold.better_mix,Threshold.better_mix]
    exact ⟨⟨h₉ (h₇ h₈),H.better h₃ h₅,h₄⟩,H.stable (fun _ => rfl) h₃ h₅⟩

end Run

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Balance
end
