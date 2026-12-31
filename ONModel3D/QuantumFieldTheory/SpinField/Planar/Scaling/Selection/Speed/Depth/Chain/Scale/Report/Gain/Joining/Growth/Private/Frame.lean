module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Experiment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Inspection

/-! A private step on the actual sample retains its corrected private output
and its entire input word. Extra fine sites lie outside the sampled cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth

open Finset Filter Reference Carrier
open Joining.Shield.Frontier (Ordered)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extent combine group)
open Carrier.Balance (batch weave tape tape_mean)
open scoped Classical Topology

variable {B : Type} [Fintype B] {m i k N : ℕ}

open Meet.Taylor (table)
open Carrier.Balance (Image attach_mean)
open Joining.Projection (historyLaw costAt)
open Recovery.Layer.Band.Tree (child)
open History (Stage)

namespace Private

variable {D U : Type} [Fintype U] {r n R R' j L₀ : ℕ} {d E : ℝ}
    {e : Experiment B m}

structure Frame (e : Experiment B m) (D U : Type) [Fintype U] (r : ℕ) where
  input : e.State → Site → D
  atom : e.State → Site → U
  time : ℕ
  kernel : Site → Word D r → Law U
  initial : Mixture e.book time e.mass
  past : ∀ x y, Earlier e.book time x y → input x = input y

namespace Frame

variable (v : Frame e D U r)

def atBox (n : ℕ) (w : e.State) : Word D n := (box n).restrict (v.input w)

def output (N : ℕ) (w : e.State) : Word U N := (box N).restrict (v.atom w)

def joint (n N : ℕ) (w : e.State) : Tile.Sample D U n N := (v.atBox n w,v.output N w)

def localLaw (N : ℕ) (w : e.State) (z : ↥(box N)) :=
  v.kernel z.val (fun d => v.input w (child r z.val d))

def Full (N : ℕ) : Prop :=
  Nonempty (Row e.book v.time (v.output N) (v.localLaw N))

def sample (h : combine N r ≤ n) (x : Word D n) : Law (Word U N) :=
  Law.array fun z => v.kernel z.val ((Tile.separate h x).1 z)

set_option maxHeartbeats 800000 in
theorem mean (h : combine N r ≤ n) (hv : v.Full N)
    (f : Tile.Sample D U n N → ℝ) (hf : ∀ y, f y ∈ Set.Icc 0 1) :
    (∑ w, e.mass w * f (v.joint n N w)) =
      ∑ w, e.mass w * (v.sample h (v.atBox n w)).mean (fun z => f (v.atBox n w,z)) := by
  obtain ⟨a⟩ := hv
  refine v.initial _ _ (fun w => hf _) (fun w =>
    ⟨Law.mean_nonneg _ (fun _ => (hf _).1),Law.mean_le _ (fun _ => (hf _).2)⟩) ?_
  intro σ u hu
  have ht := predict_row a σ (fun w z => u w * f (v.atBox n w,z))
    (fun x y he => by unfold atBox; rw [hu x y he,v.past x y he])
  simp only [Law.mean_const_mul] at ht
  exact ht

end Frame

end Private

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth
end
