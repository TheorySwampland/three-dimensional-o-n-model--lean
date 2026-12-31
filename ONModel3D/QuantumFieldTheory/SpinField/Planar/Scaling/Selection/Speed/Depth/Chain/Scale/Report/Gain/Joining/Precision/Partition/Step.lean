module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Partition.Regroup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Partition.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Layer

/-! Split an unrestricted finite activity sum into retained branches.
Each following sum ranges over precisely the objects avoiding the
chosen component, and only the chosen sites enter the next register. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision

open Finset
open Shield.Frontier.Letter
open Real (exp)
open scoped Classical

namespace Partition

variable {X I : Type} {B : ℝ} {L n j : ℕ} {v : ℕ → ℝ}
    {R : Register X} {G : Mesh X} {S : Finset I} {U Y : I → Finset X}
    {w : I → ℝ} {m : I → ℕ} {x : ℝ} {f g : Finset I → ℝ}

def total (S : Finset I) (w : I → ℝ) (f : Finset I → ℝ) :=
  ∑ T ∈ S.powerset, (∏ i ∈ T, w i) * f T

def rest (G : Mesh X) (U : I → Finset X) (S : Finset I) (P : Finset X)
    (w : I → ℝ) (f : Finset I → ℝ) (V : Finset I) :=
  total (free (G.neighbors S U) (G.hits S U P) S V) w (fun W => f (V ∪ W))

theorem step (hj : j < n) (hc : G.Capacity L) (hw : ∀ i, 0 ≤ w i)
    (hm : ∀ i ∈ S, (U i).card ≤ m i) (hy : ∀ i ∈ S, (Y i).card ≤ m i)
    (hb : ∀ a, ∑ i ∈ S with a ∈ U i, w i * exp (2*(m i:ℝ)) ≤ v j)
    (hx : x = total S w f)
    (hr : ∀ V ⊆ S, Attached (G.neighbors S U) (G.hits S U (R.current j)) V →
      Layer B L n v (j+1) (next R j (V.biUnion Y)) (rest G U S (R.current j) w f V) (g V)) :
    Layer B L n v j R x (g ∅) := by
  refine Layer.step (T := fun V => next R j (V.biUnion Y)) (m := m)
    (f := rest G U S (R.current j) w f) (g := g) hj hc hw hm hb ?_
    (fun _ _ => (count_next ..).le) (fun V hv => added_next R j hy V (mem_powerset.mp hv))
    (fun V hv => hr V (mem_powerset.mp hv))
  exact hx.trans (weighted _ _ S w f)

end Partition
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision
end
