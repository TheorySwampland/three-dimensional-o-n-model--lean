module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Clipped
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare full and partial terminal observations on the same table.
There is no factor counting the intervening layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection

open Filter Finset MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert project)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Real (exp)
open scoped Classical Topology

open Joining.Transport renaming reading → readAt
open Joining.Transport (reading_poster reading_diff expand_reading table_image)
open UniqueCFT.Report (Law)
open Meet.Taylor (table)
open Tier (Slim lo)

variable {A B : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {p : Letters A} {q : Letters B} {hp : ∀ S x, 0 < entries p S x}
    {hq : ∀ S y, 0 < entries q S y} {V : Hilbert p} {Y : Hilbert q}
    {m n N R k : ℕ} {d D c C M ε ρ : ℝ}

variable {X : Type} [Fintype X] {P : Law (Word X N)} {b : X → B}
    {u : Word X N → Word A R}

open Meet.Restart.Layer (translate)

theorem Prediction.compare {hh : Homogeneous p} {z : Site}
    (h : Prediction hp hq (translate hh z V) Y c C P b u z)
    (hd : 0 < d) (hC : 0 ≤ C) (hk : 2 ≤ k) (hM : 0 < M) (hv : Slim hp (2*k) d D V)
    (hn : n ≤ N) (hm : 2*(2*m+2)+32 ≤ n) :
    NormLE q k (8*M*((1+C)*exp (-(c/k*n))) + 6*clipLoss d D M m)
      (lo hq N Y - lo hq n Y) := by
  have hk' : 0 < k := by omega
  have hmN : m ≤ N := by omega
  have hmR := h.room m hmN
  let F := readAt hp R (translate hh z V) ∘ u
  let G (x : Word X N) := clipped hp m M V (crop hmR (u x))
  have hG : ReadsOn (fun i : ↥(box N) => i.val ∈ box (2*m+2)) G := by
    intro x y h₀
    exact congrArg (clipped hp m M V) (funext fun i => h.localInput m hmN x y h₀ (atSite hmR i)
      ((StatisticalMechanics.mem_move z i.val).mpr i.property))
  have hf : Moment P k (clipLoss d D M m) (fun x => F x - G x) :=
    pull_clip h.input hd hk hM hv hmR
  have hs := (h.guarded hn hm).localize (u := innerOutput b (box_subset hn))
    hk' (by positivity) (root_decay hk' hC c n) hM
    (F := G) (fun _ => Spin.cut_bound hM.le _) hG (sees_inner _ _) (fun _ _ e => e)
  have ha := hf.post hk' (terminal b)
  have hb := hf.post hk' (innerOutput b (box_subset hn))
  rw [← expand_reading hq N Y,← expand_reading hq n Y,
    (Hilbert.tests q).expand_refine (box_subset hn) (readAt hq n Y),(Hilbert.tests q).expand_sub]
  refine Moment.expand (hp := hq) ?_ hk'
  rw [← h.output.moment]
  refine (((ha.add hs hk').sub hb hk').mono (le_of_eq ?_)).dom ?_
  · ring
  intro x
  change |readAt hq N Y (terminal b x) - readAt hq n Y (innerOutput b (box_subset hn) x)| ≤ _
  rw [h.read,h.inner hn,expect_sub,expect_sub]
  exact le_of_eq (congrArg abs (by unfold F; ring))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end
