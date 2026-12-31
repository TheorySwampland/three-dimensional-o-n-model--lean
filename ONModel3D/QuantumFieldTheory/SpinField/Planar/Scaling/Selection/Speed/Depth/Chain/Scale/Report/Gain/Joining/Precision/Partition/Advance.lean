module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Partition.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Partition.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Partition.Payment

/-! A normalized real partition produces one exact step of
the signed recurrence. Only the empty continuation contributes
to the stationary reference value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Partition

open Finset Reference
open Acceleration.Register (Geometry title output lattice)
open Translation.Packet (Choice choices assemble attached packets Includes advance)
open Translation.Vacuum (available distant)
open Shield.Frontier.Letter (Mesh Register)
open scoped Classical

variable {m n L j : ℕ} {H r u δ B a K z : ℝ}
    {S P D V T : Finset (Finset Site)} {M : Finset Site}
    {R : Register Site} {v : ℕ → ℝ}

variable {Q E F : Region → Type} [∀ X, Fintype (Q X)]
    [∀ X, NormedAddCommGroup (E X)] [∀ X, NormedSpace ℝ (E X)]
    [∀ X, NormedAddCommGroup (F X)] [∀ X, NormedSpace ℝ (F X)]

open Translation.Packet (grid capacity grid_capacity title_size attached_eq send_size mem_packets)
open Real (exp)

variable {f : Objects → ℝ} {d : ∀ X, Q X → E X} {p : Assembly F m H S}
    {b : ∀ V T, Grouped Q E F V T}

theorem Factors.layer (h : Factors m H S D P (R.current j) f d p b)
    (g : Geometry m H r u δ) (hs : ∀ X ∈ S, Count.Connected H X)
    (hp : ∀ X ∈ P, Count.Connected H X) (hi : Includes m H S P)
    (hd : D ⊆ S) (he : available (lattice H) (title m) S (R.current j) ⊆ D)
    (hj : j < n) (hL : capacity H ≤ L) (hb : 0 ≤ B) (hv : ∀ i, 0 ≤ v i)
    (hw : ∀ y, ∑ X ∈ S with y ∈ title m X, payment d X * exp (2*X.card) ≤ v j)
    (q : Objects → ℝ)
    (more : ∀ V ∈ attached m H S (R.current j), V ∈ packets H D →
      Layer B L n v (j+1) (Translation.Packet.advance R j m V)
        (value H (outside m H P (R.current j) V) z (fun T => reading (b V T) d p)) (q V)) :
    Layer B L n v j R (value H D z f) (q ∅) := by
  let J := grid (output m S) g.positive.le
  have hc : J.Capacity L :=
    le_trans (grid_capacity _ g.positive.le) (Nat.cast_le.mpr hL)
  have hu (X) (hx : X ∈ S) := title_size (hs X hx).1 m
  let q' := fun V => if V ∈ packets H D then q V else 0
  have he₀ : ∅ ∈ packets H D := mem_packets.mpr
    ⟨empty_subset _,fun _ h => (notMem_empty _ h).elim,fun _ h => (notMem_empty _ h).elim⟩
  let f' := fun V => if V ∈ packets H D then
    value H (outside m H P (R.current j) V) z (fun T => reading (b V T) d p) else 0
  rw [show q ∅ = q' ∅ from (ite_eq_left he₀).symm]
  refine Layer.step (f := f') (g := q') (T := Translation.Packet.advance R j m) (S := S) (w := payment d) (U := title m) (m := card)
    hj hc (fun X => nonneg (d X)) hu ?_ ?_ ?_ ?_ ?_
  · intro y
    refine le_trans (le_of_eq ?_) (hw y)
    refine sum_congr ?_ (fun _ _ => rfl)
    ext
    simp only [mem_filter]
  · rw [h.split g hs hp hi hd he,attached_eq m g.positive.le]
  · exact fun _ _ => (count_next ..).le
  · intro V hV
    exact added_next R j
      (Y := Translation.Attach.send R j (title m))
      (fun X hx => (send_size R j (title m) X).trans (hu X hx)) V (mem_powerset.mp hV)
  intro V hV ha
  have hm : V ∈ attached m H S (R.current j) := by
    rw [attached_eq m g.positive.le]
    exact mem_filter.mpr ⟨hV,ha⟩
  by_cases hx : V ∈ packets H D
  · simp only [f',q',ite_eq_left hx]
    exact more V hm hx
  simp only [f',q',ite_eq_right hx]
  exact zero hc hb hv hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Partition
end
