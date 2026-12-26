module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Resample.Law
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Old.Tail
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fluctuation.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Outside.Result
import Mathlib.Tactic

/-! Single-edge rejection is charged to two center events, eight real
path events and two terminal arrow counts. All constants are uniform in the mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rare

open MeasureTheory Finset Filter Four.Stream
open Leaf (Side)
open Five.Angular (Flow)
open scoped Topology

variable {N : ℕ+} {V E : Type} {m : ℕ} {β Δ b C K R d : ℝ}
  {ω : World N V E m} {e : E}

def decay (β : ℝ) := Outside.decay β / 32
def constant (β : ℝ) := 36 * Real.sqrt (Buffer.constant β) + 2 * Old.D β
def D (β : ℝ) := Real.sqrt (61 / decay β)

theorem decay_pos (hβ : 0 < β) : 0 < decay β :=
  div_pos (Outside.decay_pos hβ) (by norm_num)

theorem decay_le (β : ℝ) : decay β ≤ 1 := by
  unfold decay
  have h : Outside.decay β ≤ 1/16 := min_le_right _ _
  linarith only [h]

theorem constant_pos (hβ : 0 < β) : 0 < constant β := by
  have := Old.D_pos hβ
  unfold constant
  positivity

theorem D_pos (hβ : 0 < β) : 0 < D β :=
  Real.sqrt_pos.mpr (div_pos (by norm_num) (decay_pos hβ))

def center (C : ℝ) (e : E) (p : Bool) : World N V E m → ℝ :=
  {ω : World N V E m | C/2 ≤ ‖ω.1.2 (e,p)‖}.indicator fun _ => 1

def path (R : ℝ) (i : Index E) : World N V E m → ℝ :=
  {ω : World N V E m | R/2 ≤ Mesh.maximum ω.2 i}.indicator fun _ => 1

def count (K : ℝ) (n : Flow (Side E)) (i : Side E) : ℝ :=
  if K < (Arrow.total n i : ℝ) then 1 else 0

def alarm (C R : ℝ) (e : E) (ω : World N V E m) :=
  (∑ p, center C e p ω) + ∑ i ∈ Fill.indices {e}, path R i ω

def excess [Fintype V] [Fintype E] (G : Graph N V E) (t : E → ℝ) (Δ K : ℝ)
    (i : Side E) (ω : World N V E m) :=
  Old.tail G t i Δ K ω / Tilted.weight G t Δ ω

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rare
end
