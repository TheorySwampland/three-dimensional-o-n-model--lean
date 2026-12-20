module

public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Local
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Separation

/-! Separate the penalty on one window from the penalties on the other
selected windows, os/vector/bridge.md, lines 40–48, and os/vector/patch.md,
lines 58–67. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity

open Strip PhaseDiagram

variable {T K : Type} [AddCommGroup T] [DecidableEq T]

def others (p : Site →+ T) (k : Fin 3) (L w : ℕ) (t : K → ℤ) (S : Finset K) : Finset T :=
  S.biUnion fun c => region p k L (t c) (w+1)

private theorem mem_of_mul_indicator_ne_zero {I : Type*} [DecidableEq I] {A : Finset I}
    {i : I} {d : ℝ} (h : d * indicator A i ≠ 0) : i ∈ A := by
  by_contra hi
  exact h (by simp [indicator, hi])

variable [Fintype T] {N : ℕ+} {p : Site →+ T} {k : Fin 3} {L w : ℕ} {t : K → ℤ}

theorem window_separates (h : Chart p k L w t) {b : K} {S : Finset K} (hb : b ∉ S)
    {u : ℕ} (hlo : w+1 ≤ u) (hhi : u ≤ 4*w) (a j : Fin N) (z z' : T → Fin N → ℝ)
    (d d' : ℝ) :
    Separates Prod.fst (torusTarget p) (region p k L (t b) u) (collar p k L (t b) u)
      (penalty a j (fun i => d * indicator (region p k L (t b) (w+1)) i) z)
      (penalty a j (fun i => d' * indicator (others p k L w t S) i) z') := by
  have hd : Disjoint (others p k L w t S) (region p k L (t b) (u+1)) := by
    rw [others, Finset.disjoint_biUnion_left]
    exact fun c hc => remote_avoids h b hhi (fun he => hb (he ▸ hc))
  refine ⟨collar_cuts p k L (t b) u, penalty_inside a j z ?_, penalty_outside a j z' ?_,
    penalty_outside a j z ?_, penalty_outside a j z' ?_⟩
  · exact fun _ hi => region_mono p k L (t b) hlo (mem_of_mul_indicator_ne_zero hi)
  · exact fun _ hi hx => Finset.disjoint_left.mp hd (mem_of_mul_indicator_ne_zero hi)
      (region_mono p k L (t b) (Nat.le_succ u) hx)
  · exact fun _ hi => Finset.disjoint_left.mp (local_avoids h b hlo hhi)
      (mem_of_mul_indicator_ne_zero hi)
  · exact fun _ hi hx => Finset.disjoint_left.mp hd (mem_of_mul_indicator_ne_zero hi)
      (Finset.mem_sdiff.mp hx).1

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity
end
