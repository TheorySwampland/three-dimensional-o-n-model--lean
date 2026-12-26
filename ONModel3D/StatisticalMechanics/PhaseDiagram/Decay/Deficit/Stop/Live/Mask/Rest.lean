module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Mask.Square
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Low.Live

/-! The square function after subtracting the innovation of the zero-field
triple is a regrouping of the endpoint estimate, positive/pinch.md (8). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open Matrix Finset Schatten Endpoint

variable {V : Type} [Fintype V] [DecidableEq V] {K m N : ℕ}
  {site : Fin K → V} {step : V × Fin m ≃ Fin K} {start : V → Fin m → ℕ}
  {F : Flow V K} {γ : Fin K → ℝ} {δ₁ : Fin K → V → ℝ} {δ₂ : Fin K → V → V → ℝ}
  {l : ℝ} {s : V → ℕ}

theorem Active.rest (hs : Active site step start s) (h : Observed F step start γ δ₁ δ₂ l N)
    (hF : F.Symmetric) (I : V → Prop) :
    norm 2 (noiseRows F.θ fun k => keep (fun _ y => I y)
      (coefRest F γ (fun k => (step.symm k).1) s k)) ≤
        √l * gapThree F start I + errTwo F m (maskTwo site m δ₂) l N I := by
  let e : V × V → ℕ := fun c => min (s c.1) (s c.2)
  have hd (k : Fin K) (c : V × V) (hc : k.val < e c) :
      maskTwo site m δ₂ k c.1 c.2 = δ₂ k c.1 c.2 := by
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hc
    exact ite_eq_left ⟨hs.held k _ h₁,hs.held k _ h₂⟩
  refine le_trans (le_of_eq ?_) (restTwo_masked h hF h.gain h.strength e (fun _ => 1) id
    (fun x => by simp [filter_eq']) (fun x u a ha => ⟨hs.order x u a.1 (lt_min_iff.mp ha).1,
      hs.order x u a.2 (lt_min_iff.mp ha).2⟩) _ hd I)
  apply (sq_eq_sq₀ (norm_nonneg 2 _) (norm_nonneg 2 _)).mp
  rw [norm_two_sq,norm_two_sq,Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  simp only [noiseRows,keep,coefRest,Flow.on,restTwo,answers,staticTwo,phaseRows,initThree,
    of_apply,Matrix.sub_apply,id,e,lt_min_iff,hF.second k x y,hF.last _ _ x y]
  by_cases hx : k.val < s x <;> by_cases hy : k.val < s y <;> by_cases ht : k.val < F.τ <;>
    by_cases hI : I y <;> simp [hx,hy,ht,hI]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
