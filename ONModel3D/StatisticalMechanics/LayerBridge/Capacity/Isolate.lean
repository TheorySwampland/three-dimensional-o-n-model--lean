module

public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Wall

/-! Pinning the exchange interactions on a separating shell makes the
log ratio vanish. The two configurations are exchanged on the interior,
including any points it shares with the shell. See ising-ii/center.md,
lines 37–44, and os/vector/bridge.md, lines 40–48. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity

open LeeYang

variable {I E : Type*} [DecidableEq I] {N : ℕ+} {D S : Finset I} {u v : E → I}

private theorem exchange_splice [Fintype E] (hc : Cuts u v D S)
    (J : E → ℝ) (j : Fin N) (σ τ : I → Spin N) :
    exchange u v J (pin S j σ) + exchange u v J (pin S j τ) =
      exchange u v J (pin S j (splice D σ τ)) + exchange u v J (pin S j (splice D τ σ)) := by
  simp only [exchange, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hu : u e ∈ S
  · by_cases h : v e ∈ D <;> simp [pin, splice, hu, h, add_comm]
  by_cases hv : v e ∈ S
  · by_cases h : u e ∈ D <;> simp [pin, splice, hv, h, add_comm]
  by_cases h : u e ∈ D
  · simp [pin, splice, h, (hc e hu hv).mp h, add_comm]
  · simp [pin, splice, h, mt (hc e hu hv).mpr h]

private theorem projection_splice [Fintype I] (D : Finset I) (f : I → ℝ)
    (j : Fin N) (σ τ : I → Spin N) :
    projection f j σ + projection f j τ =
      projection f j (splice D σ τ) + projection f j (splice D τ σ) := by
  simp only [projection, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ D <;> simp [splice, h, add_comm]

theorem Cuts.pinned_ratio [Fintype I] [Fintype E] {U V : (I → Spin N) → ℝ}
    (hc : Cuts u v D S) (J : E → ℝ) (j : Fin N) (f : I → ℝ)
    (hU : Continuous U) (hV : Continuous V) (hi : Inside D U) (ho : Outside D V) :
    ratio (fun W => Real.log (partition (pinned u v J S j f W))) U V = 0 := by
  rw [ratio, sub_eq_zero, sub_eq_iff_eq_add']
  refine log_swap D (continuous_pinned u v J S j f continuous_zero)
    (continuous_pinned u v J S j f (hU.add hV)) (continuous_pinned u v J S j f hU)
    (continuous_pinned u v J S j f hV) ?_
  intro σ τ
  have hu : U (splice D σ τ) = U τ := hi _ _ fun _ h => ite_eq_left h
  have hv : V (splice D τ σ) = V τ := ho _ _ fun _ h => ite_eq_right h
  simp only [pinned, Pi.zero_apply, Pi.add_apply, hu, hv]
  rw [add_add_add_comm, add_add_add_comm (exchange _ _ _ _),
    exchange_splice hc, projection_splice D, zero_add]
  rw [add_add_add_comm (exchange _ _ _ _ + U τ),
    add_add_add_comm (exchange _ _ _ _)]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity
end
