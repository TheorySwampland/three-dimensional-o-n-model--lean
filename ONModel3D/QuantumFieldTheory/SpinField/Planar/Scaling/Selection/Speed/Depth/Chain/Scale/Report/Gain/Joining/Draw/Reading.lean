module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Guard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Splice

/-! Use the radius test separately for each observed function.
The choice of branch depends on its center and the fixed radii,
and is uniform over phases. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw

open Finset Filter Reference
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Trial (Joint)
open scoped Classical
open Critical (mem_box_norm)
open Critical.Cut (box_subset)
open Reflect (slice)
open Trial (Pairing Nearby Distant Matches)

variable {Ω Θ U V C E : Type} {s m R R' p l L L' n : ℕ}
    {W : Tape Ω Θ U V C E s m R} {t : Θ}
variable {H a d : ℕ} {f : Task s R → ℕ} {r : Sequence s R n}
    {i : Site} {x z : Ω} {e : Task s R}

namespace Schedule

variable [Fintype Ω] [Fintype C]

def sample (h : Schedule W p l t H f r) (hw : W.Complete) (Q : Law Ω) : Pairing V Ω R :=
  Experiment.sample (h.compatible.regular hw) Q

end Schedule

namespace Schedule

variable [Fintype Ω] [Fintype Θ] [Nonempty U] [Nonempty V] [MeasurableSpace U] [MeasurableSpace V]
    {J : Joint Ω Θ U V R' R} {u : Letters U} {v : Letters V}
    {F : ∀ k, Word U k → ℝ} {κ D : ℝ}

variable (h : Schedule W p l t H f r) (hw : W.Presents J u v F p l L' L κ D)

include h hw

theorem possible (ho : H*l ≤ R) {y z : Word V (8*R)} (hm : Matches y z) :
    (r.process W p l t).Possible y z :=
  hw.possible (t := t) (fun e he => h.free (e := e) he (by omega)) hm

omit h [Nonempty V] in
theorem positive (y : Word V (8*R)) :
    0 < (r.process W p l t).marginal J.Q y := by
  rw [hw.marginal]
  exact hw.positive y

variable [Fintype C] {A : Type} {Y : Ω → A}

theorem nearby_of (ha : 10*a ≤ R) (hd : d+H*l+l ≤ a) (hi : i ∈ box (2*R+2*a))
    (hy : ∀ x z, (∀ k : Cell R, k.val ∈ Trace.window d i → W.cell k x = W.cell k z) → Y x = Y z) :
    Nearby (h.sample hw.complete J.Q) Y i a := by
  intro y z hm y' he g
  have hg := h.nearby ha (show H*l ≤ a by omega) hi
  have hr := h.reads hg hd hw.complete (g := Y) (fun x z _ => hy x z)
  exact (h.compatible.regular hw.complete).near (h.possible hw (by omega) hm)
    (positive (r := r) (t := t) hw z) (positive (r := r) (t := t) hw y') (r := fun y z => slice i a y = slice i a z)
    (fun _ => rfl) he hr g

theorem distant_of (ha : 10*a ≤ R) (hd : d+H*l+l ≤ a) (hi : i ∉ box (2*R+2*a))
    (hy : ∀ x z, W.extra x = W.extra z →
      (∀ k : Cell R, k.val ∈ Trace.window d i → W.cell k x = W.cell k z) → Y x = Y z) :
    Distant (h.sample hw.complete J.Q) Y := by
  intro y z hm g
  have hg := distant r W hi
  have hr := h.reads hg hd hw.complete (g := Y) (fun x z he => hy x z (r.fixed_eq.mp he.2).1)
  exact (h.compatible.regular hw.complete).far (h.possible hw (by omega) hm) (positive (r := r) (t := t) hw z)
    (r := Matches) (fun _ _ _ => rfl) hm hr g

end Schedule

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw
end
