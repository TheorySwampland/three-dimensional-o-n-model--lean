module

public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Wall
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Penalty
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Collar

/-! Support of one-site penalties and separation by a collar in a periodic
chart, os/vector/bridge.md, lines 40–48. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity

open Strip PhaseDiagram

variable {I : Type*} [Fintype I] {N : ℕ+} {b : I → ℝ} {D : Finset I}

theorem penalty_inside (a j : Fin N) (z : I → Fin N → ℝ) (h : ∀ i, b i ≠ 0 → i ∈ D) :
    Inside D (penalty a j b z) :=
  fun _ _ he => penalty_eq a j z fun i hi => he i (h i hi)

theorem penalty_outside (a j : Fin N) (z : I → Fin N → ℝ) (h : ∀ i, b i ≠ 0 → i ∉ D) :
    Outside D (penalty a j b z) :=
  fun _ _ he => penalty_eq a j z fun i hi => he i (h i hi)

variable {T K : Type} [AddCommGroup T] [DecidableEq T]
    {p : Site →+ T} {k : Fin 3} {L w : ℕ} {t : K → ℤ}

theorem collar_cuts (p : Site →+ T) (k : Fin 3) (L : ℕ) (t₀ : ℤ) (u : ℕ) :
    Cuts Prod.fst (torusTarget p) (region p k L t₀ u) (collar p k L t₀ u) :=
  collar_cross p k L t₀ u

theorem local_avoids (_h : Chart p k L w t) (b : K) {u : ℕ} (hlo : w+1 ≤ u) (_hhi : u ≤ 4*w) :
    Disjoint (region p k L (t b) (w+1)) (collar p k L (t b) u) :=
  Finset.disjoint_sdiff.mono_left (region_mono p k L (t b) hlo)

theorem remote_avoids (h : Chart p k L w t) (b : K) {u : ℕ} (hhi : u ≤ 4*w)
    {c : K} (hc : c ≠ b) :
    Disjoint (region p k L (t c) (w+1)) (region p k L (t b) (u+1)) := by
  have hw := h.pos
  exact h.apart (by omega) (by omega) hc

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity
