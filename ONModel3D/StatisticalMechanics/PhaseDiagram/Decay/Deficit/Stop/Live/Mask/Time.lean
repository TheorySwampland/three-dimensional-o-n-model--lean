module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Low.Mask
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Face

/-! Endpoints used for the frozen low-order estimates, positive/pinch.md (4).
The final report is an additional individual endpoint for the current test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open Endpoint

variable {V : Type} [DecidableEq V] {K m : ℕ}
  {site : Fin K → V} {step : V × Fin m ≃ Fin K} {start : V → Fin m → ℕ}

/-- Before a frozen slot's endpoint the drift is covered by the live restriction. -/
structure Active (site : Fin K → V) (step : V × Fin m ≃ Fin K)
    (start : V → Fin m → ℕ) (s : V → ℕ) : Prop where
  order : ∀ x u y, (step (x,u)).val < s y → start x u ≤ start y u
  held : ∀ k : Fin K, ∀ x, k.val < s x → count site x (k.val+1) < m

theorem count_before (ht : ∀ x u, site (step (x,u)) = x) (hc : ∀ x, count site x K ≤ m)
    {x : V} {u : Fin m} {j : ℕ} (hj : j ≤ (step (x,u)).val) :
    count site x j < m := by
  have h := (count_mono x (Nat.succ_le_of_lt (step (x,u)).isLt)).trans (hc x)
  have he := count_succ (site := site) (step (x,u))
  rw [ht] at he
  rw [he] at h
  exact (count_mono x hj).trans_lt h

theorem Sweep.active (hs : Sweep step start) (ht : ∀ x u, site (step (x,u)) = x)
    (hc : ∀ x, count site x K ≤ m) (t : Fin m) :
    Active site step start (fun x => start x t) :=
  ⟨fun x u y h => hs.order x u y t h,
    fun _ x h => count_before ht hc (h.trans_le (hs.before x t))⟩

/-- Each slot is frozen just before its own last report. -/
def finish (step : V × Fin m ≃ Fin K) (hm : 0 < m) (x : V) : ℕ :=
  (step (x,⟨m-1,by omega⟩)).val

theorem active_finish (ht : ∀ x u, site (step (x,u)) = x) (hc : ∀ x, count site x K ≤ m)
    (ho : ∀ x y u v, step (x,u) ≤ step (y,v) → start x u ≤ start y u) (hm : 0 < m) :
    Active site step start (finish step hm) :=
  ⟨fun x u y h => ho x y u ⟨m-1,by omega⟩ (Fin.le_def.mpr h.le),
    fun _ _ h => count_before ht hc (u := ⟨m-1,by omega⟩) h⟩

theorem le_finish {R : ℕ} {H : V → Fin (R+1)} (ht : ∀ x u, site (step (x,u)) = x)
    (ho : Cut.Ordered step H) (hm : 0 < m) {x : V} {k : ℕ} (hk : k < K)
    (hc : count site x k < m) : k ≤ finish step hm x := by
  obtain ⟨u,hu⟩ := Lift.later_reading (j := ⟨k,hk⟩) ht hc
  refine (Fin.le_def.mp hu).trans ?_
  by_contra! hn
  let t : Fin m := ⟨m-1,by omega⟩
  have h1 : step (x,t) < step (x,u) := hn
  have h2 : t ≤ u := ho.same_phase h1.le rfl
  have h3 : u ≤ t := Fin.le_def.mpr (by simp only [t]; omega)
  exact h1.ne (congrArg (fun j => step (x,j)) (le_antisymm h2 h3))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
