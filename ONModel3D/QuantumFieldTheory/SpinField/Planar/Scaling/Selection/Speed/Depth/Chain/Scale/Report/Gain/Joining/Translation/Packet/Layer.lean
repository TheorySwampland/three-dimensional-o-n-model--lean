module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Transition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Update
import Mathlib.Tactic.Positivity

/-! An exact attachment layer from the physical title rule, the per-object price, and agreement on separated products. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


variable {m : ℕ} {H r u δ : ℝ} {S P D T : Finset (Finset Site)}
    {C : Finset (Finset (Finset Site))} {Y : Finset Site}

open Vacuum (available distant)
variable {M : Finset Site}

open Shield.Frontier.Letter (Mesh Register)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision.Count (Connected)
open Real (exp)

open Attach (Layers retained)
variable {z f z' : Reading} {b : Finset (Finset Site) → Reading} {w : Finset Site → ℂ}
    {R : Register Site} {j n k L : ℕ} {B c a K v : ℝ}

theorem zero_layers {J : Mesh Site} (hc : J.Capacity L) (hb : 0 ≤ B) (hv : 0 ≤ v)
    (hj : j ≤ n) : Layers k n L B c v j R 0 0 := by
  induction hj using Nat.decreasingInduction generalizing R with
  | self => exact .done (by simpa using hb) (by simpa using hb)
  | of_succ j h ih =>
    have h' := Layers.packed (R := R) (S := (∅ : Finset Site)) (d := fun _ => 0)
      (U := fun _ => ∅) (Y := fun _ => ∅) (w := fun _ => 0)
      (f := fun _ => 0) (g := fun _ => 0)
      (m := k) (B := B) (c := c) (u := v) h hc (by simp) (by simp)
      (fun x => by simp; positivity) (fun _ _ _ => ih)
    simpa only [retained,saved,ite_self,mul_zero,sum_const_zero] using h'

def retainedValue (m : ℕ) (hH : 0 ≤ H) (S D : Finset (Finset Site)) (M : Finset Site)
    (w : Finset Site → ℂ) (g : Reading) (k j : ℕ) :=
  retained (grid (output m S) hH) S (title m) M w
    (fun V => if V ∈ packets H D then g V else 0) k j

theorem layer (hf : Branch m H S D P (R.current j) f w b)
    (hz : Transfer m H S P z z') (g : Geometry m H r u δ)
    (hi : Includes m H S P) (hs : ∀ X ∈ S, Connected H X) (hp : ∀ X ∈ P, Connected H X)
    (hd : D ⊆ S) (he : available (lattice H) (title m) S (R.current j) ⊆ D)
    (hj : j < n) (hL : capacity H ≤ L) (hb : 0 ≤ B) (hv : 0 ≤ v)
    (hk : 0 ≤ K) (ha : Precision.Count.constant H * exp (2-a) ≤ 1/2)
    (hw : ∀ X ∈ S, ‖w X‖ * exp (a*(X.card-1:ℕ)) ≤ K)
    (hK : allowance m H * K ≤ v * (1/4)^j)
    (q : Reading) (more : ∀ V ∈ attached m H S (R.current j), V ∈ packets H D →
      Layers k n L B c v (j+1) (advance R j m V)
        (value H P (distant (lattice H) P (R.current j ∪ output m V)) z' (b V)) (q V)) :
    Layers k n L B c v j R (value H S D z f)
      (retainedValue m g.positive.le S D (R.current j) w q k j) := by
  let J := grid (output m S) g.positive.le
  have hc : J.Capacity L :=
    le_trans (grid_capacity _ g.positive.le) (Nat.cast_le.mpr hL)
  have hu (X) (hx : X ∈ S) := title_size (hs X hx).1 m
  rw [hf.split hz g hi hs hp hd he,attached_eq m g.positive.le,retainedValue]
  refine Layers.packed (Y := Attach.send R j (title m)) hj hc hu
    (fun X hx => (send_size R j (title m) X).trans (hu _ hx)) (fun y => ?_) ?_
  · refine le_trans (le_of_eq ?_) ((budget hs m hk ha hw y).trans hK)
    refine sum_congr ?_ (fun _ _ => rfl)
    ext
    simp only [mem_filter]
  intro V hV ha
  have hm : V ∈ attached m H S (R.current j) := by
    rw [attached_eq m g.positive.le]
    exact mem_filter.mpr ⟨mem_powerset.mpr hV,ha⟩
  by_cases he : V ∈ packets H D
  · simp only [ite_eq_left he]
    exact more V hm he
  simp only [ite_eq_right he]
  exact zero_layers hc hb hv hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
