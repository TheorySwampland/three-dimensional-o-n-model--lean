module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Narrow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Fold
import Mathlib.Tactic.Linarith

/-! Compare the two prices only on the limiting, pure
magnetic words. All incoming letter graphs and all products
may be computed at the stronger price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu

open Filter
open scoped Topology

open Critical Network Network.Flow
open Network.Flow.Slot (Mass Room Placement Local scale)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed nearest phase phase_mem)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Recovery.Layer.Match
open Letter.Period.Magnetic.Packing (Grid)
open Letter.Period.Magnetic.Placement (Layout)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u γ r : ℝ} {η : Wide} {h : Room F u η γ}
    {m j n : ℕ}


open Letter.Period.Magnetic (N)
open Support (Space Fiber Carrier)
variable {v : ℝ} {θ : Wide} {p : Flow.Pattern}

variable {Δ : ℝ} {q : Room F u θ γ} {c : Placement F u}

theorem Size.allow (b : Size F r j n) (h : Room F u η γ) : r/2 ≤ u := by
  linarith only [b.small,h.lower]

def changePrice (b : Size F r j n) (h : Room F u η γ) (hη : η.val ≤ θ.val) :=
  (lower F r (b.allow h) hη).comp (clip (u := u) (r/2) r)

theorem pure_price (b : Size F r j n) (h : Room F u η γ) (q : Room F u θ γ)
    (hη : η.val ≤ θ.val) (c : Placement F u) (p : Flow.Pattern) :
    changePrice b h hη (wordGraph q p r m j n (pure q c j n Δ)) =
      wordGraph h p r m j n (pure h c j n Δ) := by
  unfold wordGraph
  split
  · rename_i hf
    change changePrice b h hη (hf.layout.product θ q.fit.one q.upper
      (fun i => unitFactor F j n Δ • Slot.point θ (q.centerLeg c (p.color i)))) =
      hf.layout.product η h.fit.one h.upper
        (fun i => unitFactor F j n Δ • Slot.point η (h.centerLeg c (p.color i)))
    rw [(hf.layout.product θ q.fit.one q.upper).map_smul_univ
      (fun _ => unitFactor F j n Δ) (fun i => Slot.point θ (q.centerLeg c (p.color i))),
      (hf.layout.product η h.fit.one h.upper).map_smul_univ
      (fun _ => unitFactor F j n Δ) (fun i => Slot.point η (h.centerLeg c (p.color i))),
      hf.layout.product_point,hf.layout.product_point,map_smul,changePrice,
      ContinuousLinearMap.comp_apply,lower_point r _ hη _ (retained b q hf _)]
    rfl
  exact map_zero _

theorem graph_price [Fintype κ] (b : Size F r j n) (h : Room F u η γ) (q : Room F u θ γ)
    (hη : η.val ≤ θ.val) (c : Placement F u) (x : κ → ℝ) :
    changePrice b h hη (graph q r m j n (pure q c j n Δ) x) =
      graph h r m j n (pure h c j n Δ) x := by
  simp only [graph,fold_apply,map_sum,map_smul,pure_price b h q hη]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu
end
