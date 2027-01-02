module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Boundary.Anchor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Probe
import Mathlib.Tactic.Ring

/-! At one marked depth the two compensating weights cancel at the unit point, before any series or time sum. The remaining factor is exactly the original point normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Boundary

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Filter Network
open Network.Flow (Wide Frame Tuning Weight Symbol)
open scoped Topology _root_.Ring Classical

variable {ι κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Frame κ} {r : ℕ} {N : Tuning κ} {o : F.Tables} {V : Flow.Family → ℝ}
    {s : F.Solvable ι N r o V} {α u : Wide} {δ θ : ℝ}

local notation "G₀" => Fin r → ℝ
local notation "M₀" => (Fin r → ℝ) →L[ℝ] Fin r → ℝ
local notation "W₀" => (κ ⊕ Fin 2) → ℝ
local notation "A₀" => (Fin r → ℝ) →L[ℝ] (κ ⊕ Fin 2) → ℝ
open Time (Margin Flat)
open Chart.Phase (geometric)

open Network.Flow (Rooted)
open Frame (rooted)

variable (s : F.Solvable ι N r o V)

theorem anchor_form (hp : F.Paid N F.bound) (Y : Flow.Family → ℝ)
    (i : κ) (c : Fin 2) (n : ℕ) :
    (anchor s).form Y ((i,c),n) =
      ∑ b, F.ends.left i b * (F.puff n * Y (F.pointChain N b c n) *
        (F.geometric s.climb rfl).form Y n) := by
  unfold anchor Frame.probe Symbol.pull Symbol.sum
  dsimp only
  refine Finset.sum_congr rfl fun b _ => ?_
  let f := fun p : κ × Fin 2 × ℕ => rooted (F.sample N b p.2.1)
  let m := fun p : κ × Fin 2 × ℕ => F.ends.left p.1 b
  let L := F.remain.pull (Prod.fst : Rooted × ℕ → Rooted) measurable_fst
  have ht : Weight.trim (F.diagram.pull f .of_discrete) Weight.one m F.bound (i,c,n) =
      F.ends.left i b :=
    Weight.trim_one F.ratio.property F.cost_pos (σ := f) .of_discrete
      (u := m) (p := (i,c,n)) (hp.probe b i c)
  have hg : Weight.trim (F.diagram.pull (F.husk N) (F.measurable_husk N)) L
      (fun p => F.puff p.2) F.bound (F.sample N b c,n) = F.puff n :=
    Weight.trim_diagram F.ratio.property F.cost_pos (F.measurable_husk N)
      (c := L) (u := fun p => F.puff p.2) (p := (F.sample N b c,n))
      (zero_le_one.trans (Flow.expense_nonneg _ _)) (hp.point b c n)
  change Weight.trim (F.diagram.pull f .of_discrete) Weight.one m F.bound (i,c,n) *
    (Weight.trim (F.diagram.pull (F.husk N) (F.measurable_husk N)) L
      (fun p => F.puff p.2) F.bound (F.sample N b c,n) * Y (F.pointChain N b c n) *
      (F.geometric s.climb rfl).form Y n) = _
  rw [ht,hg]

theorem anchor_near (hp : F.Paid N F.bound) :
    ∀ᶠ T in 𝓝 o, ∀ (α : Wide) (i : κ) (c : Fin 2) (n : ℕ),
      level _ n (slice _ α ((anchor s).map T)) (i,c) =
        ∑ b, F.ends.left i b * (F.puff n *
          Flow.value F.cost F.period_pos T α.width (F.pointChain N b c n) *
          (F.geometric s.climb rfl).map T (α,n)) := by
  filter_upwards [(anchor s).eval,(F.geometric s.climb rfl).eval] with T ht hg α i c n
  have h₁ := ht α ((i,c),n)
  have h₂ := hg α n
  rw [show (anchor s).weight = Weight.one from rfl,Weight.one_level,mul_one,anchor_form s hp] at h₁
  rw [show (F.geometric s.climb rfl).weight = Weight.one from rfl,Weight.one_level,mul_one] at h₂
  refine ((level_apply n (slice _ α ((anchor s).map T)) (i,c)).trans
    (slice_apply α ((anchor s).map T) ((i,c),n))).trans ?_
  rw [h₂]
  exact h₁

theorem anchor_base (hp : F.Paid N F.bound) (α : Wide) (i : κ) (c : Fin 2) (n : ℕ) :
    level _ n (slice _ α ((anchor s).map o)) (i,c) =
      ∑ b, F.ends.left i b * (F.puff n * V (F.pointChain N b c n) *
        (F.geometric s.climb rfl).form V n) := by
  have h := (anchor s).eval.self_of_nhds α ((i,c),n)
  rw [s.steady α,show (anchor s).weight = Weight.one from rfl,
    Weight.one_level,mul_one,anchor_form s hp] at h
  rw [level_apply,slice_apply,h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Boundary
end
