module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Inverse.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Boundary.Point
import Mathlib.Tactic.Positivity

/-! Exchange the finite outer-template probe with the absolutely summable point shells. The weight of each shell is paid at its own reference location. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse

open Filter Network
open Network.Flow (Frame Wide Tuning)
open Boundary (level slice ladder anchor embed center inject top bottom)
open scoped Classical Topology _root_.Ring

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1536

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Frame κ} {N : Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    {γ : ℝ} (s : F.Solvable ι N r o V) (u : Wide)

local notation "X₀" => (κ ⊕ Fin 2) → ℝ
local notation "G₀" => Fin r → ℝ
local notation "D₀" => (Fin r → ℝ) →L[ℝ] (κ ⊕ Fin 2) → ℝ

open MeasureTheory
local notation "A₀" => F.geometric s.climb rfl
local notation "S₀" => Shell.term (F.read o (F.husk N) (F.measurable_husk N)) F.remain (A₀) rfl

theorem point_sums (h : F.Paid N F.bound) :
    ∀ᶠ T in 𝓝 o, ∀ (u : Wide) (i : Fin F.ends.count) (d : Fin 2),
      HasSum (fun j : ℕ => (1/2:ℝ)^j * (F.puff j * sampled F T u (F.pointChain N i d j) *
        (A₀).form (sampled F T u) j))
        ((F.husks N (A₀) rfl).form (sampled F T u) (F.sample N i d)) := by
  have hc (j : ℕ) : |(1/2:ℝ)^j| ≤ (1/2:ℝ)^j := (abs_of_nonneg (by positivity)).le
  filter_upwards [discounted (S₀) F.remain rfl hc] with T ht u i d
  refine (ht u (F.sample N i d)).congr_fun fun j => ?_
  let L := F.remain.pull (Prod.fst : Flow.Rooted × ℕ → Flow.Rooted) measurable_fst
  have ht' : Flow.Weight.trim (F.diagram.pull (F.husk N) (F.measurable_husk N)) L
      (fun p => F.puff p.2) F.bound (F.sample N i d,j) = F.puff j :=
    Flow.Weight.trim_diagram F.ratio.property F.cost_pos (F.measurable_husk N)
      (c := L) (u := fun p => F.puff p.2) (p := (F.sample N i d,j))
      (zero_le_one.trans (Flow.expense_nonneg _ _)) (h.point i d j)
  have he : (S₀).form (sampled F T u) (F.sample N i d,j) =
      F.puff j * sampled F T u (F.pointChain N i d j) * (A₀).form (sampled F T u) j := by
    exact congrArg (fun y => y * sampled F T u (F.pointChain N i d j) *
      (A₀).form (sampled F T u) j) ht'
  erw [he]

theorem colors_static (h : F.Paid N F.bound) :
    ∀ᶠ T in 𝓝 o, ∀ (u : Wide) (i : κ) (d : Fin 2),
      HasSum (fun j => (1/2:ℝ)^j * Boundary.level _ j (Boundary.slice _ u ((Boundary.anchor s).map T)) (i,d))
        ((F.fixed N (A₀) rfl).form (sampled F T u) (i,d)) := by
  filter_upwards [point_sums s h,(Boundary.anchor s).eval] with T hs ht u i d
  erw [h.fixed_form]
  refine (hasSum_sum (s := Finset.univ) fun w _ => (hs u w d).mul_left
    (F.ends.left i w)).congr_fun fun j => ?_
  have hh := ht u ((i,d),j)
  erw [show (Boundary.anchor s).weight = Flow.Weight.one by rfl,Flow.Weight.one_level,mul_one,
    Boundary.anchor_form s h] at hh
  have h₁ := Boundary.level_apply j (Boundary.slice _ u ((Boundary.anchor s).map T)) (i,d)
  have h₂ := Boundary.slice_apply u ((Boundary.anchor s).map T) ((i,d),j)
  refine (congrArg ((1/2:ℝ)^j * ·) (h₁.trans (h₂.trans hh))).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse
end
