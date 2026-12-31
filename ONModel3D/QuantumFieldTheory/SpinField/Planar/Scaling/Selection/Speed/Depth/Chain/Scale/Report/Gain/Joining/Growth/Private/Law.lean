module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Private.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Mass

/-! Pass the joint distribution of the entire corrected private row to the
limit. The spatial calibration is frozen only after the box has been fixed. -/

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

variable {ι : Type} {l : Filter ι} {E₀ : ι → Experiment B m}
    {v : ∀ j, Frame (E₀ j) D U r} {K : Word D r → Law U}
    [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D]
    {p : Letters D} {hp : ∀ S x, 0 < entries p S x}

structure Aligned (l : Filter ι) (v : ∀ j, Frame (E₀ j) D U r)
    (hp : ∀ S x, 0 < entries p S x) (K : Word D r → Law U) : Prop where
  cover : ∀ N, ∀ᶠ j in l, (v j).Full N
  prior : ∀ n, Converges l E₀ (fun j => (v j).atBox n) (table p hp (box n))
  kernel : ∀ z x u, Tendsto (fun j => ((v j).kernel z x).mass u) l (𝓝 ((K x).mass u))

theorem Aligned.conditional (a : Aligned l v hp K) (h : combine N r ≤ n)
    (x : Word D n) (g : Word U N → ℝ) :
    Tendsto (fun j => ((v j).sample h x).mean g) l
      (𝓝 ((batch K (Tile.separate h x).1).mean g)) := by
  have hm (y : Word U N) : Tendsto (fun j => ((v j).sample h x).mass y) l
      (𝓝 ((batch K (Tile.separate h x).1).mass y)) :=
    tendsto_finsetProd univ fun z _ => a.kernel z.val ((Tile.separate h x).1 z) (y z)
  exact tendsto_finsetSum univ fun y _ => (hm y).mul_const (g y)

theorem Aligned.joint (a : Aligned l v hp K) (h : combine N r ≤ n) :
    Converges l E₀ (fun j => (v j).joint n N) (Tile.experiment h hp K) := by
  intro f hf
  rw [Tile.experiment,attach_mean]
  refine ((a.prior n).moving (f := fun j x => ((v j).sample h x).mean (fun y => f (x,y)))
    (fun x => a.conditional h x _)).congr' ?_
  filter_upwards [a.cover N] with j hj
  exact ((v j).mean h hj f hf).symm

def Frame.history (v : Frame e D U r) (N : ℕ) (w : e.State) :=
  weave (group D N r (v.atBox (combine N r) w)) (v.output N w)

theorem Aligned.history (a : Aligned l v hp K) (N : ℕ) :
    Converges l E₀ (fun j => (v j).history N) (historyLaw hp K N) :=
  (a.joint (le_refl (combine N r))).image (Tile.both le_rfl hp K)

end Private

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth
end
