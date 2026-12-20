module

public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Oscillation
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Swap

/-! Pin the spins on a separating surface in the exchange term only.
The surface sources are retained as one-site weights in both integrals,
ising-ii/center.md, lines 37–44 and os/vector/bridge.md, lines 40–48. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity

open Filter
open scoped Topology

open MeasureTheory LeeYang
open PhaseDiagram
open PhaseDiagram.Infrared (Generator planeGenerator)
open PhaseDiagram.Length (pole)
open scoped InnerProductSpace

variable {I E : Type*} {N : ℕ+} {a j : Fin N} {r f g : I → ℝ} {s t : ℝ}
    {H U : (I → Spin N) → ℝ}

variable [Fintype I] [DecidableEq I] [Fintype E] {S D : Finset I}
    {u v : E → I} {J : E → ℝ} {V : (I → Spin N) → ℝ} {B M : ℝ}

def indicator (S : Finset I) (i : I) : ℝ := if i ∈ S then 1 else 0

def pin (S : Finset I) (j : Fin N) (σ : I → Spin N) : I → Spin N :=
  fun i => if i ∈ S then targetSpin j else σ i

def Inside (D : Finset I) (U : (I → Spin N) → ℝ) : Prop :=
  ∀ σ τ, (∀ i ∈ D, σ i = τ i) → U σ = U τ

def Outside (D : Finset I) (U : (I → Spin N) → ℝ) : Prop :=
  ∀ σ τ, (∀ i ∉ D, σ i = τ i) → U σ = U τ

def Cuts (u v : E → I) (D S : Finset I) : Prop :=
  ∀ e, u e ∉ S → v e ∉ S → (u e ∈ D ↔ v e ∈ D)

def potential (u v : E → I) (J : E → ℝ) (j : Fin N) (f : I → ℝ)
    (U : (I → Spin N) → ℝ) (σ : I → Spin N) : ℝ :=
  exchange u v J σ + U σ + projection f j σ

def pinned (u v : E → I) (J : E → ℝ) (S : Finset I) (j : Fin N) (f : I → ℝ)
    (U : (I → Spin N) → ℝ) (σ : I → Spin N) : ℝ :=
  exchange u v J (pin S j σ) + U σ + projection f j σ

def ratio {α : Type*} [Add α] [Zero α] (P : α → ℝ) (X Y : α) : ℝ :=
  P 0 + P (X+Y) - P X - P Y

omit [Fintype I] in
theorem continuous_pin (S : Finset I) (j : Fin N) :
    Continuous (pin S j (I := I)) := by
  apply continuous_pi
  intro i
  by_cases h : i ∈ S
  · simp only [pin,ite_eq_left h]
    exact continuous_const
  · simp only [pin,ite_eq_right h]
    exact continuous_apply _

omit [DecidableEq I] in
theorem continuous_potential (u v : E → I) (J : E → ℝ) (j : Fin N) (f : I → ℝ)
    (hU : Continuous U) : Continuous (potential u v J j f U) :=
  ((continuous_exchange u v J N).add hU).add (continuous_projection f j)

theorem continuous_pinned (u v : E → I) (J : E → ℝ) (S : Finset I) (j : Fin N) (f : I → ℝ)
    (hU : Continuous U) : Continuous (pinned u v J S j f U) :=
  (((continuous_exchange u v J N).comp (continuous_pin S j)).add hU).add
    (continuous_projection f j)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity
end
