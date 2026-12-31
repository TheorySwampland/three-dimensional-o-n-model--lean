module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Inner
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose an archive ratio large enough for both the parent and the
root tree. A nested path traverses a fixed fraction of its own box.
The archive width remains independent of the last generation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Ledger
open Frontier (Layout)
open March (Middle)

variable {U T : Type} [DecidableEq U] [Fintype U] {A : Archive U}
    {R p a D : ℝ} {k h m : ℕ} {G : Mesh T R k} {i : T}

def ratio (k h m : ℕ) := max ((256:ℝ)^(2*m+1)) (2250000*k*h)

theorem ratio_large (k h m : ℕ) : 256 ≤ ratio k h m :=
  (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 256) (by omega : 2*m+1 ≠ 0)).trans
    (le_max_left _ _)

theorem Mesh.room (G : Mesh T R k) (hh : 0 < h) (i : T) (ha : 2250000*k*h ≤ a) :
    G.balls.radius i ≤ a * Lattice.spacing (G.limit i) h := by
  have hp := (spacing_small hh (G.limit_pos i)).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha hp.le)
  have ht := G.upper i
  change G.radius i ≤ _
  have hu : 100*h*Lattice.spacing (G.limit i) h = 2*(R*G.side i)/3 := spacing_eq hh (G.limit i)
  unfold Mesh.unit at ht
  linarith only [ht,congrArg ((k:ℝ) * ·) hu]

theorem Folder.middle (F : Folder G A p a) (pivot last : ℕ)
    (hh : 0 < h) (ha : 2250000*k*h ≤ a)
    (he : F.height (F.level i) ≤ 2*G.width i)
    (use : T → Prop) (hl : ∀ j, use j → F.level i < F.level j)
    (hs : ∀ j, use j → 3*G.side j ≤ G.side i) :
    Middle (G.middle use i) (F.layout pivot last D) F.stamp i
      (Lattice.spacing (G.limit i) h) (G.limit i) h := by
  have hu := G.room hh i ha
  have ht := G.wide i
  have hw := G.width_pos i
  have hm : G.limit i = 2*G.width i/3 := rfl
  refine ⟨hh,?_,fun _ => hu,?_,?_,hl,?_⟩
  · linarith only [ht,hw,hm,(spacing_small hh (G.limit_pos i)).2]
  · intro j _ hj
    change dist (G.center i) (G.center j) ≤ _ at hj ⊢
    linarith only [ht,hw,hm,hj]
  · exact he.trans ((show 2*G.width i ≤ G.balls.radius i by linarith only [ht,hw]).trans hu)
  exact fun j hj hd => G.nested hd (hs _ hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
