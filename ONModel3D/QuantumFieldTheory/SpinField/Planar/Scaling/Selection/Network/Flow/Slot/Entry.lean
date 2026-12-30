module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Display
import Mathlib.Tactic.Positivity

/-! The finite entries in the observed renewal are the actual ladder readings, with the Laurent weights on the positive terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot

open Filter
open scoped Topology

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] {F : Frame κ} {u γ : ℝ} {η : Wide} {N : Tuning κ}
    (o : F.Tables)
local notation "Z" => (ι → ℝ)
local notation "W" => Mass F u
local notation "X" => Table.Map F.Tone

def bridge (η : Wide) (x : X) (n : ℕ) (i j : κ) : ℝ :=
  ∑ q : Fin F.ends.count × Fin F.ends.count,
    (F.ends.left i q.1 * F.ends.right j q.2) *
      value F.cost F.period_pos (F.put o η.width x) η.width (F.bridge q.1 q.2 n)

theorem ladder_entries (η : Wide) (hp : F.Paid N F.bound) :
    ∀ᶠ x in 𝓝 (F.slice o η.width), ∀ n i j,
      entry i j (atLevel n (ladders o η x)) = F.rung n * bridge o η x n i j := by
  filter_upwards [sampled_entry η (F.ladders o) rfl] with x hx n i j
  rw [atLevel_entry]
  exact (hx (n,i,j)).trans (Frame.ladders_form hp o _ n i j)

namespace Room

variable (h : Room F u η γ) (p : Placement F u) {x : (ι → ℝ) → Table.Map F.Tone}
    (I : (ι → ℝ) → Mass F u) (O : (ι → ℝ) → Mass F u →L[ℝ] ℝ)

/-- The scaling convention for all the template entries at once. -/
theorem display_entries (hp : F.Paid N F.bound)
    (hx : AnalyticAt ℝ x 0) (hx₀ : x 0 = F.slice o η.width) :
    ∀ᶠ z in 𝓝 0, ∀ i j,
      entry i j ((h.display p o x I O).gram z) = bridge o η (x z) 0 i j ∧
      ∀ n, entry i j ((h.display p o x I O).step n z) =
        γ^(n+1) * bridge o η (x z) (n+1) i j := by
  have ht := hx.continuousAt.tendsto
  rw [hx₀] at ht
  filter_upwards [ht.eventually (ladder_entries o η hp)] with z hz i j
  constructor
  · change entry i j (atLevel 0 (ladders o η (x z))) = _
    rw [hz,Frame.rung,one_mul]
  intro n
  have hB : 0 < F.ratio.val := F.ratio.property
  have hr : F.rung (n+1) ≠ 0 := by rw [Frame.rung]; positivity
  change entry i j (discount F γ n • atLevel (n+1) (ladders o η (x z))) = _
  rw [map_smul,smul_eq_mul,hz,discount,← mul_assoc,div_mul_cancel₀ _ hr]

end Room

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot
end
