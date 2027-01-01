module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Payment.Code
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Payment.Budget

/-! Reduce the marked recurrence to the general layer step using zero for invalid subsets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Finset Reference
open Acceleration.Register (Geometry lattice)
open Translation.Packet (packets mem_packets grid capacity grid_capacity)
open Translation.Vacuum (edges hits distant)
open Shield.Frontier.Letter (Mesh Register Attached)
open Stress.Fixed.Construction.Mesh.Root
open Precision.Partition (Region Objects Grouped payment value)
open scoped Classical

variable {m n L j : ℕ} {H r u δ B a K z ℓ : ℝ}
    {S P D V T : Objects} {M X : Region} {p q : Marked}
    {R : Register Site} {v : ℕ → ℝ}


open Precision (Layer)
open Precision.Partition (count_next added_next)
open Translation.Packet (send_size)
open Real (exp)

def Priced (m : ℕ) (S : Objects) (w : Region → ℝ) (K : ℝ) :=
  ∀ y, ∑ i ∈ atoms S with y ∈ label m i, unit w i * exp (2*(i.1.card:ℝ)) ≤ K

theorem step {w : Region → ℝ} {f q : Marked → ℝ} {x : ℝ}
    (hH : 0 ≤ H) (hj : j < n) (hL : capacity H ≤ L) (hb : 0 ≤ B) (hv : ∀ i, 0 ≤ v i)
    (hw : ∀ X, 0 ≤ w X) (hc : Priced m S w (v j))
    (hx : x = ∑ p ∈ attached m H S (R.current j), price p.1 * ((∏ X ∈ p.1, w X) *
      if p.1 ∈ packets H D then f p else 0))
    (more : ∀ p ∈ attached m H S (R.current j), p.1 ∈ packets H D →
      Layer B L n v (j+1) (advanceRegister R j m p) (f p) (q p)) :
    Layer B L n v j R x (q empty) := by
  let J := grid (visible S m) hH
  have hJ : J.Capacity L := le_trans (grid_capacity _ hH) (Nat.cast_le.mpr hL)
  let A := eligible m H S D (R.current j)
  rw [← pull_empty m H S D (R.current j) q]
  refine Layer.step (I := Atom) (T := Translation.Packet.record R j (label m))
    (S := atoms S) (U := label m) (w := unit w) (m := fun i => i.1.card)
    (f := pull A f) (g := pull A q) hj hJ (unit_nonneg hw) (fun _ hi => label_card hi _) ?_
    ?_ (fun _ _ => (count_next ..).le) ?_ ?_
  · intro y
    refine le_trans (le_of_eq ?_) (hc y)
    refine sum_congr ?_ (fun _ _ => rfl)
    ext
    simp only [mem_filter]
  · rw [hx,coded,accepted_eq S m hH]
  · exact fun V hV => added_next R j (Y := Translation.Attach.send R j (label m))
      (fun i hi => (send_size R j (label m) i).trans (label_card hi _)) V (mem_powerset.mp hV)
  intro V _ _
  by_cases hV : V ∈ A.image code
  · obtain ⟨p,hp,rfl⟩ := mem_image.mp hV
    rw [pull_code hp,pull_code hp]
    exact more p (mem_filter.mp hp).1 (mem_filter.mp hp).2
  rw [pull,pull,dite_eq_right hV,dite_eq_right hV]
  exact Precision.Partition.zero hJ hb hv hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
